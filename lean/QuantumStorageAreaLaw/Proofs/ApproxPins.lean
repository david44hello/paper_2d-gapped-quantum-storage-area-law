-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Proofs.MatrixCore

/-!
# Proofs of Lemmas 4.8 and 4.9 (Approximate exterior pin and pinned spectral stability)

Unconditional finite-dimensional proofs of:
- `lem_4_8_approx_pin_proof`: $E = I_Q \otimes (\mathcal{D}_Q^\dagger \otimes \mathrm{id}_F)(|\Phi\rangle\langle\Phi|)$
  satisfies $0 \le E \le I$, $\langle \Psi | E | \Psi \rangle = F_e(\mathcal{D}_Q) \ge 1 - \varepsilon$,
  and $\langle a | E | a \rangle \le \varepsilon \|a\|^2$ for every $a \in \operatorname{Im}(P \otimes I_F)$
  orthogonal to $\Psi$.
- `lem_4_9_approx_spectral_proof`: $G = H \otimes I_F - I_\Lambda \otimes h^T + t(I - E)$
  ($t = W + \Delta$, $t\sqrt{\varepsilon} \le \Delta/8$) has a unique ground state $u$ with
  spectral gap $\ge \Delta/2$ and pure-state trace distance $\le 4 t \sqrt{\varepsilon} / \Delta$.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Helper lemmas for Lemma 4.8 -/

private lemma maxEntangled_normSq {D : ℕ} (hD : 1 ≤ D) :
    vecNormSq (maxEntangled D) = 1 := by
  unfold vecNormSq maxEntangled
  rw [Fintype.sum_prod_type]
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  have hterm : ∀ a : Fin D, ∑ b : Fin D, ‖if a = b then ((Real.sqrt (D : ℝ) : ℂ)⁻¹) else 0‖ ^ 2 =
      (D : ℝ)⁻¹ := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hDpos.le]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hterm]
  simp [hDpos.ne']

private lemma vecInner_mulVec_left_rect {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (u : β → ℂ) (v : α → ℂ) :
    vecInner (A.mulVec u) v = vecInner u (Aᴴ.mulVec v) := by
  simp only [vecInner_eq_dotProduct, star_mulVec, dotProduct_mulVec]

private lemma posSemidef_finset_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i hi => (hf i hi).isHermitian.eq)
  · rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_nonneg (fun i hi => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hf i hi)).2 v)

private lemma ketBra_unit_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℂ) (hu : vecNormSq u = 1) :
    (ketBra u u).PosSemidef ∧ MatrixLe (ketBra u u) 1 := by
  have hH : (ketBra u u).IsHermitian := ketBra_isHermitian u
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v => ?_⟩
    have hq : star v ⬝ᵥ (ketBra u u).mulVec v = ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by
      change vecInner v ((ketBra u u).mulVec v) = _
      rw [vecInner_ketBra, ← vecInner_conj_symm u v, Complex.star_def,
          mul_comm (starRingEnd ℂ (vecInner u v)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hq, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  · rw [matrixLe_iff_quad hH Matrix.isHermitian_one]
    intro v
    have hq : (vecInner v ((ketBra u u).mulVec v)).re = ‖vecInner u v‖ ^ 2 := by
      have hc : vecInner v ((ketBra u u).mulVec v) = ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by
        rw [vecInner_ketBra, ← vecInner_conj_symm u v, Complex.star_def,
            mul_comm (starRingEnd ℂ (vecInner u v)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hc, Complex.ofReal_re]
    rw [hq, Matrix.one_mulVec, vecInner_self_re]
    have hcs := vecInner_cauchy_schwarz_sq u v
    rwa [hu, one_mul] at hcs

private lemma conj_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix β α ℂ) {Y : Matrix β β ℂ} (hY : Y.PosSemidef) :
    (Aᴴ * Y * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hY.isHermitian.eq, Matrix.mul_assoc]
  · have h1 : star v ⬝ᵥ (Aᴴ * Y * A).mulVec v = star (A.mulVec v) ⬝ᵥ Y.mulVec (A.mulVec v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [h1]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 (A.mulVec v)

private lemma dualTensorId_posSemidef {α β F : Type*}
    [Fintype α] [Fintype β] [Fintype F] [DecidableEq α] [DecidableEq β] [DecidableEq F]
    (dec : CPTPMap α β) {Y : Matrix (β × F) (β × F) ℂ} (hY : Y.PosSemidef) :
    (dec.dualTensorId Y).PosSemidef := by
  unfold CPTPMap.dualTensorId
  refine posSemidef_finset_sum Finset.univ _ (fun a _ => ?_)
  have h1 : (dec.kraus a)ᴴ ⊗ₖ (1 : Matrix F F ℂ) = (dec.kraus a ⊗ₖ (1 : Matrix F F ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [h1]
  exact conj_posSemidef _ hY

private lemma dualTensorId_one {α β F : Type*}
    [Fintype α] [Fintype β] [Fintype F] [DecidableEq α] [DecidableEq β] [DecidableEq F]
    (dec : CPTPMap α β) :
    dec.dualTensorId (1 : Matrix (β × F) (β × F) ℂ) = 1 := by
  unfold CPTPMap.dualTensorId
  have hterm : ∀ a : Fin dec.numKraus,
      ((dec.kraus a)ᴴ ⊗ₖ (1 : Matrix F F ℂ)) * (1 : Matrix (β × F) (β × F) ℂ) *
        (dec.kraus a ⊗ₖ (1 : Matrix F F ℂ)) =
        ((dec.kraus a)ᴴ * dec.kraus a) ⊗ₖ (1 : Matrix F F ℂ) := by
    intro a
    rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp_rw [hterm]
  ext ⟨x₁, f₁⟩ ⟨x₂, f₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [← Finset.sum_mul]
  have htp := congr_fun (congr_fun dec.trace_preserving x₁) x₂
  simp only [Matrix.sum_apply, Matrix.one_apply] at htp
  rw [htp]
  by_cases hx : x₁ = x₂ <;> by_cases hf : f₁ = f₂ <;> simp [hx, hf]

private lemma dualTensorId_sub {α β F : Type*}
    [Fintype α] [Fintype β] [Fintype F] [DecidableEq α] [DecidableEq β] [DecidableEq F]
    (dec : CPTPMap α β) (Y₁ Y₂ : Matrix (β × F) (β × F) ℂ) :
    dec.dualTensorId (Y₁ - Y₂) = dec.dualTensorId Y₁ - dec.dualTensorId Y₂ := by
  unfold CPTPMap.dualTensorId
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => by rw [Matrix.mul_sub, Matrix.sub_mul])

private lemma embedExtOp_posSemidef {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] (Q : Finset Λ)
    {M : Matrix (Config {z : Λ // z ∉ Q} q × F) (Config {z : Λ // z ∉ Q} q × F) ℂ}
    (hM : M.PosSemidef) : (embedExtOp Q M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext ⟨x, a⟩ ⟨y, b⟩
    simp only [embedExtOp, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : (∀ z ∈ Q, y z = x z) ↔ (∀ z ∈ Q, x z = y z) :=
      ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
    by_cases hxy : ∀ z ∈ Q, x z = y z
    · have hyx := hiff.mpr hxy
      rw [ite_eq_left_iff.mpr (fun h => absurd hxy h), ite_eq_left_iff.mpr (fun h => absurd hyx h)]
      exact congr_fun (congr_fun hM.isHermitian.eq _) _
    · have hyx : ¬(∀ z ∈ Q, y z = x z) := fun h => hxy (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxy), ite_eq_right_iff.mpr (fun h => absurd h hyx), star_zero]
  · let e : Config Q q × Config {z : Λ // z ∉ Q} q ≃ Config Λ q := {
      toFun := fun p => mergeCfg Q p.1 p.2
      invFun := fun x => (fun z => x z.1, fun z => x z.1)
      left_inv := fun ⟨cQ, cE⟩ => by
        ext z
        · simp [mergeCfg, z.2]
        · simp [mergeCfg, z.2]
      right_inv := fun x => by
        funext z; dsimp only; unfold mergeCfg; split_ifs <;> rfl
    }
    let eF : (Config Q q × (Config {z : Λ // z ∉ Q} q × F)) ≃ (Config Λ q × F) :=
      (Equiv.prodAssoc _ _ _).symm.trans (e.prodCongr (Equiv.refl F))
    have hsum : star v ⬝ᵥ (embedExtOp Q M).mulVec v =
        ∑ cQ : Config Q q,
          star (fun p : Config {z : Λ // z ∉ Q} q × F => v (mergeCfg Q cQ p.1, p.2)) ⬝ᵥ
          M.mulVec (fun p : Config {z : Λ // z ∉ Q} q × F => v (mergeCfg Q cQ p.1, p.2)) := by
      unfold dotProduct Matrix.mulVec
      rw [← Equiv.sum_comp eF]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun cQ _ => ?_)
      refine Finset.sum_congr rfl (fun ⟨cE₁, f₁⟩ _ => ?_)
      congr 1
      change ∑ p : Config Λ q × F, embedExtOp Q M (mergeCfg Q cQ cE₁, f₁) p * v p =
        ∑ p : Config {z : Λ // z ∉ Q} q × F, M (cE₁, f₁) p * v (mergeCfg Q cQ p.1, p.2)
      rw [← Equiv.sum_comp eF]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single cQ]
      · refine Finset.sum_congr rfl (fun ⟨cE₂, f₂⟩ _ => ?_)
        change embedExtOp Q M (mergeCfg Q cQ cE₁, f₁) (mergeCfg Q cQ cE₂, f₂) * v (mergeCfg Q cQ cE₂, f₂) =
          M (cE₁, f₁) (cE₂, f₂) * v (mergeCfg Q cQ cE₂, f₂)
        congr 1
        dsimp only [embedExtOp, Matrix.of_apply]
        have hcond : ∀ z ∈ Q, mergeCfg Q cQ cE₁ z = mergeCfg Q cQ cE₂ z := by
          intro z hz; simp [mergeCfg, hz]
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hr1 : (fun z : {z : Λ // z ∉ Q} => mergeCfg Q cQ cE₁ z.1) = cE₁ := by
          funext z; simp [mergeCfg, z.2]
        have hr2 : (fun z : {z : Λ // z ∉ Q} => mergeCfg Q cQ cE₂ z.1) = cE₂ := by
          funext z; simp [mergeCfg, z.2]
        rw [hr1, hr2]
      · intro cQ' _ hcQ'
        refine Finset.sum_eq_zero (fun ⟨cE₂, f₂⟩ _ => ?_)
        change embedExtOp Q M (mergeCfg Q cQ cE₁, f₁) (mergeCfg Q cQ' cE₂, f₂) * v (mergeCfg Q cQ' cE₂, f₂) = 0
        have hnot : ¬ (∀ z ∈ Q, mergeCfg Q cQ cE₁ z = mergeCfg Q cQ' cE₂ z) := by
          intro h
          apply hcQ'.symm
          funext z
          have hz := h z.1 z.2
          simpa [mergeCfg, z.2] using hz
        dsimp only [embedExtOp, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      · intro h; exact absurd (Finset.mem_univ cQ) h
    rw [hsum]
    exact Finset.sum_nonneg (fun cQ _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _)

private lemma embedExtOp_one {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] (Q : Finset Λ) :
    embedExtOp (q := q) (F := F) Q 1 = 1 := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [embedExtOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hQ : ∀ z ∈ Q, x z = y z
  · rw [ite_eq_left_iff.mpr (fun h => absurd hQ h)]
    have hiff : ((fun z : {z : Λ // z ∉ Q} => x z.1) = (fun z : {z : Λ // z ∉ Q} => y z.1) ∧ a = b) ↔
        (x = y ∧ a = b) := by
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        funext z; by_cases hz : z ∈ Q
        · exact hQ z hz
        · exact congr_fun h1 ⟨z, hz⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    by_cases h : x = y ∧ a = b
    · rw [ite_eq_left_iff.mpr (fun h' => absurd (hiff.mpr h) h'),
          ite_eq_left_iff.mpr (fun h' => absurd h h')]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd (hiff.mp h') h),
          ite_eq_right_iff.mpr (fun h' => absurd h' h)]
  · have hne : ¬(x = y ∧ a = b) := fun ⟨hxy, _⟩ => hQ (fun z _ => congr_fun hxy z)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hQ), ite_eq_right_iff.mpr (fun h => absurd h hne)]

private lemma embedExtOp_sub {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    {F : Type*} [DecidableEq F] (Q : Finset Λ)
    (M₁ M₂ : Matrix (Config {z : Λ // z ∉ Q} q × F) (Config {z : Λ // z ∉ Q} q × F) ℂ) :
    embedExtOp Q (M₁ - M₂) = embedExtOp Q M₁ - embedExtOp Q M₂ := by
  ext p r
  simp only [embedExtOp, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

private lemma psd_ortho_pair_sum_le_trace {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℂ} (hB : B.PosSemidef) (u v : α → ℂ)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) (huv : vecInner u v = 0) :
    (vecInner u (B.mulVec u)).re + (vecInner v (B.mulVec v)).re ≤ B.trace.re := by
  -- Use eigenbasis of B: B = ∑ λ_j |e_j⟩⟨e_j| with λ_j ≥ 0
  have hH := hB.isHermitian
  let e : α → (α → ℂ) := fun j => ⇑(hH.eigenvectorBasis j)
  have he_nn : ∀ j, 0 ≤ hH.eigenvalues j := hB.eigenvalues_nonneg
  have he_unit : ∀ j, vecNormSq (e j) = 1 := by
    intro j
    have h := hH.eigenvectorBasis.inner_eq_ite j j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    have h1 : vecInner (e j) (e j) = 1 := by simpa [vecInner, dotProduct, mul_comm, e] using h
    rw [vecInner_self] at h1
    exact_mod_cast h1
  -- For each j, |⟨u, e_j⟩|^2 + |⟨v, e_j⟩|^2 ≤ ‖e_j‖^2 = 1 (Bessel inequality for orthonormal {u, v})
  have hbessel : ∀ j, ‖vecInner u (e j)‖ ^ 2 + ‖vecInner v (e j)‖ ^ 2 ≤ 1 := by
    intro j
    let w := e j - vecInner u (e j) • u - vecInner v (e j) • v
    have hwnn : 0 ≤ vecNormSq w := vecNormSq_nonneg w
    have hw_calc : vecNormSq w = 1 - ‖vecInner u (e j)‖ ^ 2 - ‖vecInner v (e j)‖ ^ 2 := by
      dsimp [w]
      have hv_u : vecInner v u = 0 := by rw [← vecInner_conj_symm, huv, star_zero]
      rw [vecNormSq_sub, vecNormSq_sub, vecNormSq_smul, vecNormSq_smul, hu, hv, he_unit j,
          mul_one, mul_one, vecInner_sub_left, vecInner_smul_left, vecInner_smul_right,
          vecInner_smul_right, vecInner_smul_right, huv, mul_zero, mul_zero, sub_zero]
      have h1 : (vecInner u (e j) * vecInner (e j) u).re = ‖vecInner u (e j)‖ ^ 2 := by
        rw [← vecInner_conj_symm u (e j), Complex.star_def, Complex.mul_conj,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h2 : (vecInner v (e j) * vecInner (e j) v).re = ‖vecInner v (e j)‖ ^ 2 := by
        rw [← vecInner_conj_symm v (e j), Complex.star_def, Complex.mul_conj,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      linarith
    linarith
  -- Express ⟨x, B x⟩ = ∑ λ_j |⟨x, e_j⟩|^2
  have hquad : ∀ x : α → ℂ, (vecInner x (B.mulVec x)).re =
      ∑ j : α, hH.eigenvalues j * ‖vecInner x (e j)‖ ^ 2 := by
    intro x
    let ex : EuclideanSpace ℂ α := WithLp.toLp 2 x
    have hexp : x = ∑ j : α, vecInner (e j) x • e j := by
      have hsum := hH.eigenvectorBasis.sum_repr' ex
      funext a
      have ha := congr_arg (fun y : EuclideanSpace ℂ α => y.ofLp a) hsum
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at ha
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show x a = ex.ofLp a from rfl, ← ha]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hin : inner ℂ (hH.eigenvectorBasis j) ex = vecInner (e j) x := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [vecInner, dotProduct, mul_comm, e, ex]
      rw [hin]
    have hBx : B.mulVec x = ∑ j : α, ((hH.eigenvalues j : ℂ) * vecInner (e j) x) • e j := by
      conv_lhs => rw [hexp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have heig_j : B.mulVec (e j) = (hH.eigenvalues j : ℂ) • e j := hH.mulVec_eigenvectorBasis j
      rw [Matrix.mulVec_smul, heig_j, smul_smul, mul_comm]
    have hlin_r : ∀ (a' : α → ℂ) (f : α → α → ℂ), vecInner a' (∑ k, f k) = ∑ k, vecInner a' (f k) := by
      intro a' f; unfold vecInner; simp_rw [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
    have hlin_l : ∀ (f : α → α → ℂ) (b' : α → ℂ), vecInner (∑ j, f j) b' = ∑ j, vecInner (f j) b' := by
      intro f b'; unfold vecInner; simp_rw [Finset.sum_apply, star_sum, Finset.sum_mul]; exact Finset.sum_comm
    have he_ortho : ∀ j k, vecInner (e j) (e k) = if j = k then 1 else 0 := by
      intro j k
      have h := hH.eigenvectorBasis.inner_eq_ite j k
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [vecInner, dotProduct, mul_comm, e] using h
    have hcalc : vecInner x (B.mulVec x) =
        ∑ j : α, ((hH.eigenvalues j * ‖vecInner x (e j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hBx]
      conv_lhs => arg 1; rw [hexp]
      rw [hlin_l]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hlin_r]
      have hterm : ∀ k, vecInner (vecInner (e j) x • e j)
          (((hH.eigenvalues k : ℂ) * vecInner (e k) x) • e k) =
          if j = k then ((hH.eigenvalues j * ‖vecInner x (e j)‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k
        rw [vecInner_smul_left, vecInner_smul_right, he_ortho j k]
        split_ifs with hjk
        · subst hjk
          rw [mul_one, Complex.star_def]
          have hnorm_symm : ‖vecInner x (e j)‖ = ‖vecInner (e j) x‖ := by
            rw [← vecInner_conj_symm (e j) x, Complex.star_def, Complex.norm_conj]
          rw [hnorm_symm]
          have hnc : vecInner (e j) x * (starRingEnd ℂ) (vecInner (e j) x) =
              ((‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (starRingEnd ℂ) (vecInner (e j) x) * ((hH.eigenvalues j : ℂ) * vecInner (e j) x)
              = (hH.eigenvalues j : ℂ) * (vecInner (e j) x * (starRingEnd ℂ) (vecInner (e j) x)) := by ring
            _ = (hH.eigenvalues j : ℂ) * ((‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by rw [hnc]
            _ = ((hH.eigenvalues j * ‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        · simp
      simp_rw [hterm]
      simp
    rw [hcalc, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [Complex.ofReal_re])
  have htr : B.trace.re = ∑ j : α, hH.eigenvalues j := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [ht, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  rw [hquad u, hquad v, htr, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hb := hbessel j
  have hnn := he_nn j
  nlinarith

theorem lem_4_8_approx_pin_proof
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (hD : 1 ≤ D) (P : SpinOp Λ q) (V : Matrix (Config Λ q) (Fin D) ℂ)
    (Q : Finset Λ) (dec : CPTPMap (Config {z : Λ // z ∉ Q} q) (Fin D)) (ε : ℝ)
    (hIso : RangeIsometry V P)
    (hFid : 1 - ε ≤ entFidelity V Q dec) :
    let E := approxPinOp Q dec
    let Ψ := purifiedState V
    let PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
    E.PosSemidef ∧
    MatrixLe E 1 ∧
    (vecInner Ψ (E.mulVec Ψ)).re = entFidelity V Q dec ∧
    1 - ε ≤ (vecInner Ψ (E.mulVec Ψ)).re ∧
    ∀ a : Config Λ q × Fin D → ℂ,
      PF.mulVec a = a → vecInner Ψ a = 0 →
      (vecInner a (E.mulVec a)).re ≤ ε * vecNormSq a := by
  dsimp only
  set E := approxPinOp Q dec
  set Ψ := purifiedState V
  set PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  have hΦ_unit : vecNormSq (maxEntangled D) = 1 := maxEntangled_normSq hD
  obtain ⟨hΦ_psd, hΦ_le1⟩ := ketBra_unit_bounds (maxEntangled D) hΦ_unit
  have hE_psd : E.PosSemidef :=
    embedExtOp_posSemidef Q (dualTensorId_posSemidef dec hΦ_psd)
  have hE_le1 : MatrixLe E 1 := by
    unfold MatrixLe
    dsimp [E, approxPinOp]
    rw [← embedExtOp_one Q, ← embedExtOp_sub Q, ← dualTensorId_one dec, ← dualTensorId_sub dec]
    exact embedExtOp_posSemidef Q (dualTensorId_posSemidef dec hΦ_le1)
  refine ⟨hE_psd, hE_le1, rfl, hFid, ?_⟩
  -- Trace of compressed B = (Vᴴ ⊗ 1) E (V ⊗ 1) equals 1
  let VI : Matrix (Config Λ q × Fin D) (Fin D × Fin D) ℂ := V ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  let B : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := VIᴴ * E * VI
  have hB_psd : B.PosSemidef := conj_posSemidef VI hE_psd
  have hVI_mul : VI * VIᴴ = PF := by
    dsimp [VI, PF]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hIso.range_eq, mul_one]
  have hVI_iso : VIᴴ * VI = 1 := by
    dsimp [VI]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hIso.iso, mul_one]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hVI_Φ : VI.mulVec (maxEntangled D) = Ψ := by
    funext ⟨x, b⟩
    dsimp [VI, Ψ, purifiedState, maxEntangled, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ a : Fin D, ∑ b' : Fin D,
        (V x a * (if b = b' then 1 else 0)) * (if a = b' then ((Real.sqrt (D : ℝ) : ℂ)⁻¹) else 0) =
        if a = b then ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * V x b else 0 := by
      intro a
      rw [Finset.sum_eq_single b]
      · by_cases hab : a = b
        · subst hab; simp [mul_comm]
        · simp [hab]
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp only [Matrix.one_apply]
    simp_rw [hsum]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ b) h
  -- Compute trace B = 1
  have hB_trace : B.trace = 1 := by
    dsimp [B]
    rw [Matrix.trace_mul_cycle, hVI_mul, Matrix.trace_mul_comm]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
    have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hinv_sq : ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (D : ℝ) : ℂ)⁻¹) = (D : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      have hsq : ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) =
          ((Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hsq, Real.mul_self_sqrt hDpos.le]; norm_cast
    have hE_PF_tr : (E * PF).trace = (D : ℂ)⁻¹ * P.trace := by
      -- Expand trace (E * PF) explicitly via Kraus operators
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      -- Simplify PF (y, f') (x, f) = P y x * δ_{f', f}
      have hstep1 : ∀ x : Config Λ q, ∀ f : Fin D,
          ∑ y : Config Λ q, ∑ f' : Fin D, E (x, f) (y, f') * PF (y, f') (x, f) =
          ∑ y : Config Λ q, E (x, f) (y, f) * P y x := by
        intro x f
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_eq_single f]
        · simp [PF, Matrix.kroneckerMap_apply]
        · intro f' _ hf'; simp [PF, Matrix.kroneckerMap_apply, hf']
        · intro h; exact absurd (Finset.mem_univ f) h
      simp_rw [hstep1]
      -- Now evaluate ∑ f, E (x, f) (y, f)
      rw [Finset.sum_comm]
      -- Swap sums so f is innermost: ∑ x, ∑ y, (∑ f, E (x, f) (y, f)) * P y x
      have hswap : ∑ f : Fin D, ∑ x : Config Λ q, ∑ y : Config Λ q, E (x, f) (y, f) * P y x =
          ∑ x : Config Λ q, ∑ y : Config Λ q, (∑ f : Fin D, E (x, f) (y, f)) * P y x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [Finset.sum_mul])
      rw [hswap]
      have hsum_E : ∀ x y : Config Λ q,
          ∑ f : Fin D, E (x, f) (y, f) = if x = y then (D : ℂ)⁻¹ else 0 := by
        intro x y
        dsimp only [E, approxPinOp, embedExtOp, Matrix.of_apply]
        by_cases hQ : ∀ z ∈ Q, x z = y z
        · simp_rw [ite_eq_left_iff.mpr (fun h => absurd hQ h)]
          let x' : Config {z : Λ // z ∉ Q} q := fun z => x z.1
          let y' : Config {z : Λ // z ∉ Q} q := fun z => y z.1
          have hdual_sum : ∑ f : Fin D,
              dec.dualTensorId (ketBra (maxEntangled D) (maxEntangled D)) (x', f) (y', f) =
              (D : ℂ)⁻¹ * (∑ a : Fin dec.numKraus, (dec.kraus a)ᴴ * dec.kraus a) x' y' := by
            unfold CPTPMap.dualTensorId
            simp only [Matrix.sum_apply]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have hK : ∀ f : Fin D,
                (((dec.kraus a)ᴴ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
                  ketBra (maxEntangled D) (maxEntangled D) *
                  (dec.kraus a ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))) (x', f) (y', f) =
                (D : ℂ)⁻¹ * ((dec.kraus a)ᴴ x' f * dec.kraus a f y') := by
              intro f
              simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
                Matrix.one_apply, ketBra, Matrix.of_apply, maxEntangled]
              rw [Finset.sum_eq_single f]
              · rw [Finset.sum_eq_single f]
                · simp only [↓reduceIte, mul_one]
                  rw [Finset.sum_eq_single f]
                  · rw [Finset.sum_eq_single f]
                    · simp only [↓reduceIte, mul_one]
                      calc (dec.kraus a)ᴴ x' f * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * star (Real.sqrt (D : ℝ) : ℂ)⁻¹) * dec.kraus a f y'
                          = ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * star (Real.sqrt (D : ℝ) : ℂ)⁻¹) * ((dec.kraus a)ᴴ x' f * dec.kraus a f y') := by ring
                        _ = (D : ℂ)⁻¹ * ((dec.kraus a)ᴴ x' f * dec.kraus a f y') := by rw [hinv_sq]
                    · intro d _ hd; simp [hd.symm]
                    · intro h; exact absurd (Finset.mem_univ f) h
                  · intro c _ hc
                    refine Finset.sum_eq_zero (fun d _ => ?_)
                    by_cases hfd : f = d
                    · subst hfd; simp [hc]
                    · simp [hfd]
                  · intro h; exact absurd (Finset.mem_univ f) h
                · intro d _ hd; simp [hd.symm]
                · intro h; exact absurd (Finset.mem_univ f) h
              · intro c _ hc
                refine Finset.sum_eq_zero (fun d _ => ?_)
                by_cases hdf : d = f
                · subst hdf
                  have hcd : c ≠ d := hc
                  have h0 : (if c = d then (Real.sqrt (D : ℝ) : ℂ)⁻¹ else 0) = 0 :=
                    ite_eq_right_iff.mpr (fun h => absurd h hcd)
                  simp [h0]
                · have h0 : (if d = f then (1 : ℂ) else 0) = 0 :=
                    ite_eq_right_iff.mpr (fun h => absurd h hdf)
                  simp [h0]
              · intro h; exact absurd (Finset.mem_univ f) h
            simp_rw [hK]
            rw [← Finset.mul_sum, Matrix.mul_apply]
          rw [hdual_sum, dec.trace_preserving, Matrix.one_apply]
          have hxy_iff : x' = y' ↔ x = y := by
            constructor
            · intro h; funext z
              by_cases hz : z ∈ Q
              · exact hQ z hz
              · exact congr_fun h ⟨z, hz⟩
            · intro h; subst h; rfl
          by_cases hxy : x = y
          · simp [hxy, hxy_iff.mpr hxy]
          · simp [hxy, mt hxy_iff.mp hxy]
        · simp only [hQ, ↓reduceIte, Finset.sum_const_zero]
          have hne : x ≠ y := fun h => hQ (fun z _ => congr_fun h z)
          simp [hne]
      simp_rw [hsum_E]
      have hdiag : ∀ x : Config Λ q,
          ∑ y : Config Λ q, (if x = y then (D : ℂ)⁻¹ else 0) * P y x = (D : ℂ)⁻¹ * P x x := by
        intro x
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hdiag]
      rw [← Finset.mul_sum]
    rw [hE_PF_tr]
    have hPtr : P.trace = (D : ℂ) := by
      rw [← hIso.range_eq, Matrix.trace_mul_comm, hIso.iso, Matrix.trace_one, Fintype.card_fin]
    rw [hPtr, inv_mul_cancel₀ hDne]
  -- Now prove ⟨a, E a⟩ ≤ ε ‖a‖^2 for PF a = a and a ⊥ Ψ
  intro a ha_in ha_orth
  let u : Fin D × Fin D → ℂ := VIᴴ.mulVec a
  have hVI_u : VI.mulVec u = a := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, hVI_mul, ha_in]
  have hu_normSq : vecNormSq u = vecNormSq a := by
    have h1 : (vecNormSq u : ℂ) = vecInner u u := (vecInner_self u).symm
    have h2 : vecInner u u = vecInner a a := by
      dsimp [u]
      rw [vecInner_mulVec_left_rect, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
          hVI_mul, ha_in]
    rw [h2, vecInner_self] at h1
    exact_mod_cast h1
  have hu_orth : vecInner (maxEntangled D) u = 0 := by
    dsimp [u]
    rw [← hVI_Φ, vecInner_mulVec_left_rect] at ha_orth
    exact ha_orth
  have hquad_eq : vecInner u (B.mulVec u) = vecInner a (E.mulVec a) := by
    dsimp [B]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVI_u, ← vecInner_mulVec_left_rect, hVI_u]
  by_cases ha0 : vecNormSq a = 0
  · have ha_eq0 : a = 0 := (vecNormSq_eq_zero_iff a).mp ha0
    subst ha_eq0
    simp [vecInner, vecNormSq, Matrix.mulVec_zero]
  · have ha_pos : 0 < vecNormSq a := lt_of_le_of_ne (vecNormSq_nonneg a) (Ne.symm ha0)
    have hu_pos : 0 < vecNorm u := by unfold vecNorm; rw [hu_normSq]; exact Real.sqrt_pos.mpr ha_pos
    let uhat : Fin D × Fin D → ℂ := ((vecNorm u : ℂ)⁻¹) • u
    have huhat_unit : vecNormSq uhat = 1 := by
      dsimp [uhat]
      rw [vecNormSq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
          ← vecNorm_sq u, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hu_pos.ne')]
    have huhat_orth : vecInner (maxEntangled D) uhat = 0 := by
      dsimp [uhat]; rw [vecInner_smul_right, hu_orth, mul_zero]
    have hsum_le := psd_ortho_pair_sum_le_trace hB_psd (maxEntangled D) uhat hΦ_unit huhat_unit huhat_orth
    rw [hB_trace, Complex.one_re] at hsum_le
    have hΦ_B : (vecInner (maxEntangled D) (B.mulVec (maxEntangled D))).re = entFidelity V Q dec := by
      dsimp [B, entFidelity, E, Ψ]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVI_Φ, ← vecInner_mulVec_left_rect, hVI_Φ]
    have huhat_B : (vecInner uhat (B.mulVec uhat)).re =
        (vecInner a (E.mulVec a)).re / vecNormSq a := by
      dsimp only [uhat]
      rw [Matrix.mulVec_smul, vecInner_smul_left, vecInner_smul_right, hquad_eq,
          Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hmul : (vecNorm u : ℂ)⁻¹ * ((vecNorm u : ℂ)⁻¹ * vecInner a (E.mulVec a)) =
          ((vecNormSq a : ℝ)⁻¹ : ℂ) * vecInner a (E.mulVec a) := by
        rw [← hu_normSq, ← vecNorm_sq u, sq]; push_cast; ring
      rw [hmul, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, inv_mul_eq_div]
    rw [hΦ_B, huhat_B] at hsum_le
    have hdiv : (vecInner a (E.mulVec a)).re / vecNormSq a ≤ ε := by linarith
    exact (div_le_iff₀ ha_pos).mp hdiv

/-! ## Proof of Lemma 4.9 (Pinned Hamiltonian spectral stability) -/

private lemma psd_cauchy_schwarz {α : Type*} [Fintype α] [DecidableEq α]
    {E : Matrix α α ℂ} (hE : E.PosSemidef) (a b : α → ℂ) :
    (vecInner a (E.mulVec b)).re ≤
      Real.sqrt (vecInner a (E.mulVec a)).re * Real.sqrt (vecInner b (E.mulVec b)).re := by
  have ha_nn : 0 ≤ (vecInner a (E.mulVec a)).re := posSemidef_quad_nonneg hE a
  have hb_nn : 0 ≤ (vecInner b (E.mulVec b)).re := posSemidef_quad_nonneg hE b
  -- For all real s, ⟨a - s b, E (a - s b)⟩ ≥ 0
  have hdisc : ∀ s : ℝ,
      0 ≤ (vecInner a (E.mulVec a)).re - 2 * s * (vecInner a (E.mulVec b)).re +
          s ^ 2 * (vecInner b (E.mulVec b)).re := by
    intro s
    have hnn := posSemidef_quad_nonneg hE (a - (s : ℂ) • b)
    have hexp : (vecInner (a - (s : ℂ) • b) (E.mulVec (a - (s : ℂ) • b))).re =
        (vecInner a (E.mulVec a)).re - 2 * s * (vecInner a (E.mulVec b)).re +
        s ^ 2 * (vecInner b (E.mulVec b)).re := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, vecInner_sub_left, vecInner_sub_right,
          vecInner_sub_right, vecInner_smul_left, vecInner_smul_left, vecInner_smul_right,
          vecInner_smul_right, Complex.star_def, Complex.conj_ofReal]
      have hsym : vecInner b (E.mulVec a) = star (vecInner a (E.mulVec b)) := by
        rw [vecInner_conj_symm, vecInner_mulVec_left, hE.isHermitian.eq]
      rw [hsym]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.star_def, Complex.conj_re]
      ring
    linarith
  by_cases hb0 : (vecInner b (E.mulVec b)).re = 0
  · rw [hb0, Real.sqrt_zero, mul_zero]
    by_contra hpos
    push Not at hpos
    have h := hdisc ((vecInner a (E.mulVec a)).re / (vecInner a (E.mulVec b)).re + 1)
    rw [hb0, mul_zero, add_zero] at h
    have hsimp : ((vecInner a (E.mulVec a)).re / (vecInner a (E.mulVec b)).re + 1) *
        (vecInner a (E.mulVec b)).re = (vecInner a (E.mulVec a)).re + (vecInner a (E.mulVec b)).re := by
      field_simp [hpos.ne']
    nlinarith
  · have hb_pos : 0 < (vecInner b (E.mulVec b)).re := lt_of_le_of_ne hb_nn (Ne.symm hb0)
    have h := hdisc ((vecInner a (E.mulVec b)).re / (vecInner b (E.mulVec b)).re)
    have hsq : ((vecInner a (E.mulVec b)).re) ^ 2 ≤
        (vecInner a (E.mulVec a)).re * (vecInner b (E.mulVec b)).re := by
      have hmul := mul_le_mul_of_nonneg_right h hb_pos.le
      have hsimp : ((vecInner a (E.mulVec a)).re -
          2 * ((vecInner a (E.mulVec b)).re / (vecInner b (E.mulVec b)).re) * (vecInner a (E.mulVec b)).re +
          ((vecInner a (E.mulVec b)).re / (vecInner b (E.mulVec b)).re) ^ 2 * (vecInner b (E.mulVec b)).re) *
          (vecInner b (E.mulVec b)).re =
          (vecInner a (E.mulVec a)).re * (vecInner b (E.mulVec b)).re - ((vecInner a (E.mulVec b)).re) ^ 2 := by
        field_simp [hb_pos.ne']; ring
      linarith
    have hsq2 : ((vecInner a (E.mulVec b)).re) ^ 2 ≤
        (Real.sqrt (vecInner a (E.mulVec a)).re * Real.sqrt (vecInner b (E.mulVec b)).re) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      exact hsq
    have hrhs_nn : 0 ≤ Real.sqrt (vecInner a (E.mulVec a)).re * Real.sqrt (vecInner b (E.mulVec b)).re := by
      positivity
    by_cases hneg : (vecInner a (E.mulVec b)).re ≤ 0
    · linarith
    · exact le_of_sq_le_sq hsq2 hrhs_nn

private lemma contraction_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA_psd : A.PosSemidef) (hA_le : MatrixLe A 1) (v : α → ℂ) :
    vecNormSq (A.mulVec v) ≤ (vecInner v (A.mulVec v)).re := by
  -- Use eigenbasis of A: eigenvalues λ_j ∈ [0, 1], so λ_j^2 ≤ λ_j
  have hH := hA_psd.isHermitian
  have h1 : ∀ j, 0 ≤ hH.eigenvalues j := hA_psd.eigenvalues_nonneg
  have h2 : ∀ j, hH.eigenvalues j ≤ 1 := by
    intro j
    have hq := (matrixLe_iff_quad hH Matrix.isHermitian_one).mp hA_le (⇑(hH.eigenvectorBasis j))
    have heig : A.mulVec (⇑(hH.eigenvectorBasis j)) = (hH.eigenvalues j : ℂ) • (⇑(hH.eigenvectorBasis j)) :=
      hH.mulVec_eigenvectorBasis j
    have hunit : vecNormSq (⇑(hH.eigenvectorBasis j)) = 1 := by
      have h := hH.eigenvectorBasis.inner_eq_ite j j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      have h' : vecInner (⇑(hH.eigenvectorBasis j)) (⇑(hH.eigenvectorBasis j)) = 1 := by
        simpa [vecInner, dotProduct, mul_comm] using h
      rw [vecInner_self] at h'
      exact_mod_cast h'
    rw [heig, vecInner_smul_right, Matrix.one_mulVec, vecInner_self, hunit] at hq
    simpa using hq
  let e : α → (α → ℂ) := fun j => ⇑(hH.eigenvectorBasis j)
  have h_expand : v = ∑ j : α, vecInner (e j) v • e j := by
    let ev : EuclideanSpace ℂ α := WithLp.toLp 2 v
    have hsum := hH.eigenvectorBasis.sum_repr' ev
    funext a
    have ha := congr_arg (fun y : EuclideanSpace ℂ α => y.ofLp a) hsum
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show v a = ev.ofLp a from rfl, ← ha]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hin : inner ℂ (hH.eigenvectorBasis j) ev = vecInner (e j) v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [vecInner, dotProduct, mul_comm, e, ev]
    rw [hin]
  have hAv : A.mulVec v = ∑ j : α, ((hH.eigenvalues j : ℂ) * vecInner (e j) v) • e j := by
    conv_lhs => rw [h_expand]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have heig_j : A.mulVec (e j) = (hH.eigenvalues j : ℂ) • e j := hH.mulVec_eigenvectorBasis j
    rw [Matrix.mulVec_smul, heig_j, smul_smul, mul_comm]
  have he_ortho : ∀ j k, vecInner (e j) (e k) = if j = k then 1 else 0 := by
    intro j k
    have h := hH.eigenvectorBasis.inner_eq_ite j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [vecInner, dotProduct, mul_comm, e] using h
  have hlin_r : ∀ (a' : α → ℂ) (f : α → α → ℂ), vecInner a' (∑ k, f k) = ∑ k, vecInner a' (f k) := by
    intro a' f; unfold vecInner; simp_rw [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
  have hlin_l : ∀ (f : α → α → ℂ) (b' : α → ℂ), vecInner (∑ j, f j) b' = ∑ j, vecInner (f j) b' := by
    intro f b'; unfold vecInner; simp_rw [Finset.sum_apply, star_sum, Finset.sum_mul]; exact Finset.sum_comm
  have hnorm_Av : vecNormSq (A.mulVec v) = ∑ j : α, (hH.eigenvalues j) ^ 2 * ‖vecInner (e j) v‖ ^ 2 := by
    have h := (vecInner_self (A.mulVec v)).symm
    conv_rhs at h => rw [hAv, hlin_l]
    have hsum : ∑ j : α, vecInner (((hH.eigenvalues j : ℂ) * vecInner (e j) v) • e j)
        (∑ k : α, ((hH.eigenvalues k : ℂ) * vecInner (e k) v) • e k) =
        ∑ j : α, (((hH.eigenvalues j) ^ 2 * ‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hlin_r]
      have ht : ∀ k, vecInner (((hH.eigenvalues j : ℂ) * vecInner (e j) v) • e j)
          (((hH.eigenvalues k : ℂ) * vecInner (e k) v) • e k) =
          if j = k then (((hH.eigenvalues j) ^ 2 * ‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k
        rw [vecInner_smul_left, vecInner_smul_right, he_ortho j k]
        split_ifs with hjk
        · subst hjk
          rw [mul_one, Complex.star_def, map_mul, Complex.conj_ofReal]
          have hnc : vecInner (e j) v * (starRingEnd ℂ) (vecInner (e j) v) =
              ((‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc ((hH.eigenvalues j : ℂ) * (starRingEnd ℂ) (vecInner (e j) v)) *
                ((hH.eigenvalues j : ℂ) * vecInner (e j) v)
              = ((hH.eigenvalues j : ℂ) ^ 2) * (vecInner (e j) v * (starRingEnd ℂ) (vecInner (e j) v)) := by ring
            _ = ((hH.eigenvalues j : ℂ) ^ 2) * ((‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by rw [hnc]
            _ = (((hH.eigenvalues j) ^ 2 * ‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        · simp
      simp_rw [ht]; simp
    rw [hsum] at h
    have hre := congr_arg Complex.re h
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    exact hre
  have hquad_Av : (vecInner v (A.mulVec v)).re = ∑ j : α, hH.eigenvalues j * ‖vecInner (e j) v‖ ^ 2 := by
    have h : vecInner v (A.mulVec v) = ∑ j : α, ((hH.eigenvalues j * ‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hAv]
      conv_lhs => arg 1; rw [h_expand]
      rw [hlin_l]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hlin_r]
      have ht : ∀ k, vecInner (vecInner (e j) v • e j)
          (((hH.eigenvalues k : ℂ) * vecInner (e k) v) • e k) =
          if j = k then ((hH.eigenvalues j * ‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k
        rw [vecInner_smul_left, vecInner_smul_right, he_ortho j k]
        split_ifs with hjk
        · subst hjk
          rw [mul_one, Complex.star_def]
          have hnc : vecInner (e j) v * (starRingEnd ℂ) (vecInner (e j) v) =
              ((‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (starRingEnd ℂ) (vecInner (e j) v) * ((hH.eigenvalues j : ℂ) * vecInner (e j) v)
              = (hH.eigenvalues j : ℂ) * (vecInner (e j) v * (starRingEnd ℂ) (vecInner (e j) v)) := by ring
            _ = (hH.eigenvalues j : ℂ) * ((‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by rw [hnc]
            _ = ((hH.eigenvalues j * ‖vecInner (e j) v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        · simp
      simp_rw [ht]; simp
    rw [h, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [Complex.ofReal_re])
  rw [hnorm_Av, hquad_Av]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have h1j := h1 j; have h2j := h2 j
  have hsq : hH.eigenvalues j ^ 2 ≤ hH.eigenvalues j := by nlinarith
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

set_option maxHeartbeats 800000 in
theorem lem_4_9_approx_spectral_proof
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    (hD : 1 ≤ D) (H P : Matrix α α ℂ) (V : Matrix α (Fin D) ℂ)
    (E : Matrix (α × Fin D) (α × Fin D) ℂ)
    (w W Δ ε : ℝ)
    (hBand : HasGappedBand H P 0 w Δ D)
    (hIso : RangeIsometry V P)
    (hw : 0 ≤ w) (hwW : w ≤ W) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε)
    (hSmall : (W + Δ) * Real.sqrt ε ≤ Δ / 8)
    (hE_psd : E.PosSemidef)
    (hE_le : MatrixLe E 1)
    (hE_psi : 1 - ε ≤ (vecInner (purifiedState V) (E.mulVec (purifiedState V))).re)
    (hE_orth : ∀ a : α × Fin D → ℂ,
      (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)).mulVec a = a →
      vecInner (purifiedState V) a = 0 →
      (vecInner a (E.mulVec a)).re ≤ ε * vecNormSq a) :
    let h := Vᴴ * H * V
    let t := W + Δ
    let G := H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) -
             (1 : Matrix α α ℂ) ⊗ₖ h.transpose + (t : ℂ) • (1 - E)
    ∃ (u : α × Fin D → ℂ) (lam0 : ℝ),
      HasUniqueGroundState G u lam0 (Δ / 2) ∧
      pureTraceDist u (purifiedState V) ≤ 4 * t * Real.sqrt ε / Δ := by
  dsimp only
  set h : Matrix (Fin D) (Fin D) ℂ := Vᴴ * H * V
  set t : ℝ := W + Δ
  set HI : Matrix (α × Fin D) (α × Fin D) ℂ := H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  set IhT : Matrix (α × Fin D) (α × Fin D) ℂ := (1 : Matrix α α ℂ) ⊗ₖ h.transpose
  set H₀ : Matrix (α × Fin D) (α × Fin D) ℂ := HI - IhT
  set G : Matrix (α × Fin D) (α × Fin D) ℂ := H₀ + (t : ℂ) • (1 - E)
  set PF : Matrix (α × Fin D) (α × Fin D) ℂ := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  set Ψ : α × Fin D → ℂ := purifiedState V
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hsqrtε_le : Real.sqrt ε ≤ 1 / 8 := by
    have h1 : Δ * Real.sqrt ε ≤ t * Real.sqrt ε :=
      mul_le_mul_of_nonneg_right (by dsimp [t]; linarith) (Real.sqrt_nonneg ε)
    nlinarith
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by
    have h1 : Real.sqrt ε ≤ 1 := by linarith
    have h2 : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε).symm
    nlinarith [Real.sqrt_nonneg ε]
  have htε_le : t * ε ≤ Δ / 8 := by
    have : t * ε ≤ t * Real.sqrt ε := mul_le_mul_of_nonneg_left hε_le_sqrt ht_pos.le
    linarith
  -- Basic Hermitian & projection facts
  have hh_herm : h.IsHermitian := by
    dsimp [h]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hBand.h_herm.eq, Matrix.mul_assoc]
  have hhT_herm : h.transpose.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hij := congr_fun (congr_fun hh_herm.eq j) i
    simpa [Matrix.conjTranspose_apply] using hij
  have hHI_herm : HI.IsHermitian := by
    dsimp [HI]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hBand.h_herm.eq, Matrix.conjTranspose_one]
  have hIhT_herm : IhT.IsHermitian := by
    dsimp [IhT]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hhT_herm.eq]
  have hH₀_herm : H₀.IsHermitian := hHI_herm.sub hIhT_herm
  have hG_herm : G.IsHermitian := by
    refine hH₀_herm.add ?_
    have h1 := Matrix.isHermitian_one.sub hE_psd.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1.eq]
  have hPF_proj : IsOrthProj PF := by
    refine ⟨?_, ?_⟩
    · dsimp [PF]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hBand.p_proj.1.eq, Matrix.conjTranspose_one]
    · dsimp [PF]; rw [← Matrix.mul_kronecker_mul, hBand.p_proj.2, mul_one]
  -- Unit norm of Ψ
  have hΨ_unit : vecNormSq Ψ = 1 := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
    unfold vecNormSq Ψ purifiedState
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : ∀ b : Fin D, ∑ x : α, ‖((Real.sqrt (D : ℝ) : ℂ)⁻¹) * V x b‖ ^ 2 = (D : ℝ)⁻¹ := by
      intro b
      have hnorm : ∀ x : α, ‖((Real.sqrt (D : ℝ) : ℂ)⁻¹) * V x b‖ ^ 2 = (D : ℝ)⁻¹ * ‖V x b‖ ^ 2 := by
        intro x
        rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hDpos.le]
      simp_rw [hnorm]
      rw [← Finset.mul_sum]
      have hVV := congr_fun (congr_fun hIso.iso b) b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hVV
      have hre := congr_arg Complex.re hVV
      have hsum_eq : (∑ x : α, star (V x b) * V x b).re = ∑ x : α, ‖V x b‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsum_eq, Complex.one_re] at hre
      rw [hre, mul_one]
    simp_rw [hcol]
    simp [hDpos.ne']
  -- PF Ψ = Ψ
  have hPF_Ψ : PF.mulVec Ψ = Ψ := by
    funext ⟨x, b⟩
    dsimp [PF, Ψ, purifiedState, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.one_apply]
    have hsum : ∀ y : α, ∑ b' : Fin D,
        P x y * (if b = b' then 1 else 0) * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * V y b') =
        (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (P x y * V y b) := by
      intro y
      rw [Finset.sum_eq_single b]
      · simp; ring
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp_rw [hsum]
    rw [← Finset.mul_sum]
    have hPV : (P * V) x b = V x b := by
      have : P * V = V := by rw [← hIso.range_eq, Matrix.mul_assoc, hIso.iso, Matrix.mul_one]
      rw [this]
    simpa [Matrix.mul_apply] using congr_arg ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * ·) hPV
  -- H₀ Ψ = 0
  have hH₀_Ψ : H₀.mulVec Ψ = 0 := by
    have hPV : H * V = V * h := by
      dsimp [h]
      calc H * V = H * (P * V) := by
            congr 1; rw [← hIso.range_eq, Matrix.mul_assoc, hIso.iso, Matrix.mul_one]
        _ = (H * P) * V := (Matrix.mul_assoc H P V).symm
        _ = (P * H) * V := by rw [hBand.comm]
        _ = (V * Vᴴ) * H * V := by rw [hIso.range_eq]
        _ = V * (Vᴴ * H * V) := by simp [Matrix.mul_assoc]
    funext ⟨x, b⟩
    dsimp only [H₀, HI, IhT, Ψ]
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    change (HI.mulVec (purifiedState V)) (x, b) - (IhT.mulVec (purifiedState V)) (x, b) = 0
    rw [sub_eq_zero]
    dsimp only [HI, IhT]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, purifiedState]
    have hL : ∑ y : α, ∑ b' : Fin D,
        H x y * (if b = b' then 1 else 0) * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * V y b') =
        (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (H * V) x b := by
      have h1 : ∀ y : α, ∑ b' : Fin D,
          H x y * (if b = b' then 1 else 0) * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * V y b') =
          (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (H x y * V y b) := by
        intro y
        rw [Finset.sum_eq_single b]
        · simp; ring
        · intro b' _ hb'; simp [hb'.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      simp_rw [h1]
      rw [← Finset.mul_sum, Matrix.mul_apply]
    have hR : ∑ y : α, ∑ b' : Fin D,
        (if x = y then 1 else 0) * h.transpose b b' * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * V y b') =
        (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (V * h) x b := by
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_mul, Matrix.transpose_apply]
        have h1 : ∀ b' : Fin D, h b' b * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * V x b') =
            (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (V x b' * h b' b) := fun b' => by ring
        simp_rw [h1]
        rw [← Finset.mul_sum, Matrix.mul_apply]
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hL, hR, hPV]
  -- Spectral bounds on h.transpose: 0 ≤ h.transpose ≤ w
  have hhT_bounds : ∀ v : Fin D → ℂ,
      0 ≤ (vecInner v (h.transpose.mulVec v)).re ∧
      (vecInner v (h.transpose.mulVec v)).re ≤ w * vecNormSq v := by
    intro v
    let sv : Fin D → ℂ := star v
    let u : α → ℂ := V.mulVec sv
    have hu_in : P.mulVec u = u := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, ← hIso.range_eq, Matrix.mul_assoc, hIso.iso, Matrix.mul_one]
    have hu_norm : vecNormSq u = vecNormSq v := by
      have h1 : (vecNormSq u : ℂ) = vecInner u u := (vecInner_self u).symm
      have h2 : vecInner u u = vecInner sv sv := by
        dsimp [u]; rw [vecInner_mulVec_left_rect, Matrix.mulVec_mulVec, hIso.iso, Matrix.one_mulVec]
      have h3 : vecNormSq sv = vecNormSq v := by
        unfold vecNormSq sv; refine Finset.sum_congr rfl (fun i _ => by simp)
      rw [h2, vecInner_self, h3] at h1
      exact_mod_cast h1
    have hquad_eq : vecInner v (h.transpose.mulVec v) = vecInner u (H.mulVec u) := by
      have h1 : vecInner u (H.mulVec u) = vecInner sv (h.mulVec sv) := by
        dsimp [u, h]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecInner_mulVec_left_rect]
      rw [h1]
      unfold vecInner Matrix.mulVec dotProduct sv
      simp only [Pi.star_apply, star_star, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hquad_eq]
    have hPHP : vecInner u ((P * H * P).mulVec u) = vecInner u (H.mulVec u) := by
      rw [vecInner_sandwich P H hBand.p_proj.1, hu_in]
    have hPHP_herm : (P * H * P).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hBand.p_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
    have h0P_herm : ((0 : ℝ) : ℂ) • P = 0 := by simp
    have hlo := (matrixLe_iff_quad (by rw [h0P_herm]; exact Matrix.isHermitian_zero) hPHP_herm).mp hBand.band_lo u
    have hhi := (matrixLe_iff_quad hPHP_herm (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hBand.p_proj.1.eq])).mp hBand.band_hi u
    rw [hPHP, h0P_herm, Matrix.zero_mulVec] at hlo
    have hlo0 : (vecInner u 0).re = 0 := by simp [vecInner]
    rw [hlo0] at hlo
    rw [hPHP, Matrix.smul_mulVec, hu_in, vecInner_smul_right, vecInner_self, hu_norm] at hhi
    simp only [zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hhi
    exact ⟨hlo, hhi⟩
  have hH₀_comm_PF : H₀ * PF = PF * H₀ := by
    dsimp [H₀, HI, IhT, PF]
    rw [sub_mul, mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hBand.comm, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul]
  have hH₀_quad_in : ∀ a : α × Fin D → ℂ, PF.mulVec a = a →
      (-w) * vecNormSq a ≤ (vecInner a (H₀.mulVec a)).re := by
    intro a ha
    have hHI_nn : 0 ≤ (vecInner a (HI.mulVec a)).re := by
      -- For each slice b, a_b := fun x => a (x, b) lies in Im P, so ⟨a_b, H a_b⟩ ≥ 0
      have hslice : vecInner a (HI.mulVec a) = ∑ b : Fin D, vecInner (fun x => a (x, b)) (H.mulVec (fun x => a (x, b))) := by
        unfold vecInner HI Matrix.mulVec dotProduct
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun x _ => ?_))
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_eq_single b]
        · simp [Matrix.kroneckerMap_apply]
        · intro b' _ hb'; simp [Matrix.kroneckerMap_apply, hb'.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hslice, Complex.re_sum]
      refine Finset.sum_nonneg (fun b _ => ?_)
      have hab_in : P.mulVec (fun x => a (x, b)) = fun x => a (x, b) := by
        funext x
        have hx := congr_fun ha (x, b)
        dsimp only [PF, Matrix.mulVec, dotProduct] at hx
        rw [Fintype.sum_prod_type] at hx
        have hs : ∀ y : α, ∑ b' : Fin D, (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) (x, b) (y, b') * a (y, b') =
            P x y * a (y, b) := by
          intro y
          rw [Finset.sum_eq_single b]
          · simp [Matrix.kroneckerMap_apply]
          · intro b' _ hb'; simp [Matrix.kroneckerMap_apply, hb'.symm]
          · intro h; exact absurd (Finset.mem_univ b) h
        change ∑ y : α, P x y * a (y, b) = a (x, b)
        rw [← hx]
        refine Finset.sum_congr rfl (fun y _ => (hs y).symm)
      have hPHP_herm : (P * H * P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hBand.p_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
      have h0P : ((0 : ℝ) : ℂ) • P = 0 := by simp
      have hlo := (matrixLe_iff_quad (by rw [h0P]; exact Matrix.isHermitian_zero) hPHP_herm).mp
        hBand.band_lo (fun x => a (x, b))
      rw [vecInner_sandwich P H hBand.p_proj.1, hab_in, h0P, Matrix.zero_mulVec] at hlo
      have h0re : (vecInner (fun x => a (x, b)) 0).re = 0 := by simp [vecInner]
      rwa [h0re] at hlo
    have hIhT_hi : (vecInner a (IhT.mulVec a)).re ≤ w * vecNormSq a := by
      have hslice : (vecInner a (IhT.mulVec a)).re =
          ∑ x : α, (vecInner (fun b => a (x, b)) (h.transpose.mulVec (fun b => a (x, b)))).re := by
        have h1 : vecInner a (IhT.mulVec a) =
            ∑ x : α, vecInner (fun b => a (x, b)) (h.transpose.mulVec (fun b => a (x, b))) := by
          unfold vecInner IhT Matrix.mulVec dotProduct
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun b _ => ?_))
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply]
          · intro y _ hy; simp [Matrix.kroneckerMap_apply, hy.symm]
          · intro h'; exact absurd (Finset.mem_univ x) h'
        rw [h1, Complex.re_sum]
      have hnorm_slice : vecNormSq a = ∑ x : α, vecNormSq (fun b => a (x, b)) := by
        unfold vecNormSq; rw [Fintype.sum_prod_type]
      rw [hslice, hnorm_slice, Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => (hhT_bounds (fun b => a (x, b))).2)
    dsimp [H₀]; rw [Matrix.sub_mulVec, vecInner_sub_right, Complex.sub_re]
    linarith
  have hH₀_quad_out : ∀ b : α × Fin D → ℂ, PF.mulVec b = 0 →
      Δ * vecNormSq b ≤ (vecInner b (H₀.mulVec b)).re := by
    intro b hb
    have hHI_lo : (w + Δ) * vecNormSq b ≤ (vecInner b (HI.mulVec b)).re := by
      have hslice : (vecInner b (HI.mulVec b)).re =
          ∑ f : Fin D, (vecInner (fun x => b (x, f)) (H.mulVec (fun x => b (x, f)))).re := by
        have h1 : vecInner b (HI.mulVec b) =
            ∑ f : Fin D, vecInner (fun x => b (x, f)) (H.mulVec (fun x => b (x, f))) := by
          unfold vecInner HI Matrix.mulVec dotProduct
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun x _ => ?_))
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single f]
          · simp [Matrix.kroneckerMap_apply]
          · intro f' _ hf'; simp [Matrix.kroneckerMap_apply, hf'.symm]
          · intro h'; exact absurd (Finset.mem_univ f) h'
        rw [h1, Complex.re_sum]
      have hnorm_slice : vecNormSq b = ∑ f : Fin D, vecNormSq (fun x => b (x, f)) := by
        unfold vecNormSq; rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hslice, hnorm_slice, Finset.mul_sum]
      refine Finset.sum_le_sum (fun f _ => ?_)
      have hbf_out : (1 - P).mulVec (fun x => b (x, f)) = fun x => b (x, f) := by
        have hPf : P.mulVec (fun x => b (x, f)) = 0 := by
          funext x
          have hx := congr_fun hb (x, f)
          dsimp only [PF, Matrix.mulVec, dotProduct] at hx
          rw [Fintype.sum_prod_type] at hx
          have hs : ∀ y : α, ∑ f' : Fin D, (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) (x, f) (y, f') * b (y, f') =
              P x y * b (y, f) := by
            intro y
            rw [Finset.sum_eq_single f]
            · simp [Matrix.kroneckerMap_apply]
            · intro f' _ hf'; simp [Matrix.kroneckerMap_apply, hf'.symm]
            · intro h'; exact absurd (Finset.mem_univ f) h'
          change ∑ y : α, P x y * b (y, f) = 0
          rw [Pi.zero_apply] at hx
          rw [← hx]
          refine Finset.sum_congr rfl (fun y _ => (hs y).symm)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPf, sub_zero]
      have hQ_proj := isOrthProj_sub_one hBand.p_proj
      have hR_herm : ((1 - P) * H * (1 - P)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hQ_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
      have hL_herm : (((0 + w + Δ : ℝ) : ℂ) • (1 - P)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQ_proj.1.eq]
      have hq := (matrixLe_iff_quad hL_herm hR_herm).mp hBand.gap_bound (fun x => b (x, f))
      rw [vecInner_sandwich (1 - P) H hQ_proj.1, hbf_out, Matrix.smul_mulVec, hbf_out,
          vecInner_smul_right, vecInner_self] at hq
      simpa [zero_add] using hq
    have hIhT_hi : (vecInner b (IhT.mulVec b)).re ≤ w * vecNormSq b := by
      have hslice : (vecInner b (IhT.mulVec b)).re =
          ∑ x : α, (vecInner (fun f => b (x, f)) (h.transpose.mulVec (fun f => b (x, f)))).re := by
        have h1 : vecInner b (IhT.mulVec b) =
            ∑ x : α, vecInner (fun f => b (x, f)) (h.transpose.mulVec (fun f => b (x, f))) := by
          unfold vecInner IhT Matrix.mulVec dotProduct
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun f _ => ?_))
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply]
          · intro y _ hy; simp [Matrix.kroneckerMap_apply, hy.symm]
          · intro h'; exact absurd (Finset.mem_univ x) h'
        rw [h1, Complex.re_sum]
      have hnorm_slice : vecNormSq b = ∑ x : α, vecNormSq (fun f => b (x, f)) := by
        unfold vecNormSq; rw [Fintype.sum_prod_type]
      rw [hslice, hnorm_slice, Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => (hhT_bounds (fun f => b (x, f))).2)
    dsimp [H₀]; rw [Matrix.sub_mulVec, vecInner_sub_right, Complex.sub_re]
    linarith
  -- Lower bound on x ⊥ Ψ: ⟨x, G x⟩ ≥ (3/4) Δ ‖x‖^2
  have hG_orth : ∀ x : α × Fin D → ℂ, vecInner Ψ x = 0 →
      (3 / 4 : ℝ) * Δ * vecNormSq x ≤ (vecInner x (G.mulVec x)).re := by
    intro x hx
    let a := PF.mulVec x
    let b := (1 - PF).mulVec x
    have hsplit : x = a + b := by dsimp [a, b]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have ha_in : PF.mulVec a = a := by dsimp [a]; rw [Matrix.mulVec_mulVec, hPF_proj.2]
    have hb_out : PF.mulVec b = 0 := by
      dsimp [b]; rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hPF_proj.2, sub_self, Matrix.zero_mulVec]
    have hab_orth : vecInner a b = 0 := by
      rw [← ha_in, vecInner_mulVec_left, hPF_proj.1.eq, hb_out]; simp [vecInner]
    have hnorm_split : vecNormSq x = vecNormSq a + vecNormSq b := by
      conv_lhs => rw [hsplit]
      rw [vecNormSq_add, hab_orth]; simp
    have ha_orth_Ψ : vecInner Ψ a = 0 := by
      dsimp only [a]
      calc vecInner Ψ (PF.mulVec x)
          = vecInner (PF.mulVec Ψ) (PF.mulVec x) := by rw [hPF_Ψ]
        _ = vecInner Ψ (PFᴴ.mulVec (PF.mulVec x)) := vecInner_mulVec_left PF Ψ _
        _ = vecInner Ψ (PF.mulVec x) := by rw [hPF_proj.1.eq, Matrix.mulVec_mulVec, hPF_proj.2]
        _ = vecInner (PFᴴ.mulVec Ψ) x := by
              rw [vecInner_mulVec_left, Matrix.conjTranspose_conjTranspose]
        _ = 0 := by rw [hPF_proj.1.eq, hPF_Ψ, hx]
    -- H₀ cross term vanishes since H₀ commutes with PF
    have hH₀_cross : vecInner a (H₀.mulVec b) = 0 := by
      rw [← ha_in, vecInner_mulVec_left, hPF_proj.1.eq, Matrix.mulVec_mulVec, ← hH₀_comm_PF,
          ← Matrix.mulVec_mulVec, hb_out, Matrix.mulVec_zero]; simp [vecInner]
    have hH₀_cross2 : vecInner b (H₀.mulVec a) = 0 := by
      have h1 := congr_arg star hH₀_cross
      rw [vecInner_conj_symm, vecInner_mulVec_left, hH₀_herm.eq, star_zero] at h1
      exact h1
    have hH₀_x : (vecInner x (H₀.mulVec x)).re =
        (vecInner a (H₀.mulVec a)).re + (vecInner b (H₀.mulVec b)).re := by
      conv_lhs => rw [hsplit]
      rw [Matrix.mulVec_add, vecInner_add_left, vecInner_add_right, vecInner_add_right,
          hH₀_cross, hH₀_cross2, add_zero, zero_add, Complex.add_re]
    -- Bound ⟨x, E x⟩ ≤ ε ‖a‖^2 + 2 √ε ‖a‖ ‖b‖ + ‖b‖^2
    have hEa : (vecInner a (E.mulVec a)).re ≤ ε * vecNormSq a := hE_orth a ha_in ha_orth_Ψ
    have hEb : (vecInner b (E.mulVec b)).re ≤ vecNormSq b := by
      have hq := (matrixLe_iff_quad hE_psd.isHermitian Matrix.isHermitian_one).mp hE_le b
      rwa [Matrix.one_mulVec, vecInner_self_re] at hq
    have hE_cross : (vecInner a (E.mulVec b)).re ≤ Real.sqrt ε * vecNorm a * vecNorm b := by
      have hcs := psd_cauchy_schwarz hE_psd a b
      have h1 : Real.sqrt (vecInner a (E.mulVec a)).re ≤ Real.sqrt ε * vecNorm a := by
        unfold vecNorm
        rw [← Real.sqrt_mul hε]
        exact Real.sqrt_le_sqrt hEa
      have h2 : Real.sqrt (vecInner b (E.mulVec b)).re ≤ vecNorm b := Real.sqrt_le_sqrt hEb
      calc (vecInner a (E.mulVec b)).re
          ≤ Real.sqrt (vecInner a (E.mulVec a)).re * Real.sqrt (vecInner b (E.mulVec b)).re := hcs
        _ ≤ (Real.sqrt ε * vecNorm a) * vecNorm b :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))
        _ = Real.sqrt ε * vecNorm a * vecNorm b := by ring
    have hEx_le : (vecInner x (E.mulVec x)).re ≤
        ε * vecNormSq a + 2 * Real.sqrt ε * vecNorm a * vecNorm b + vecNormSq b := by
      have hexp : (vecInner x (E.mulVec x)).re =
          (vecInner a (E.mulVec a)).re + (vecInner b (E.mulVec b)).re +
          2 * (vecInner a (E.mulVec b)).re := by
        conv_lhs => rw [hsplit]
        rw [Matrix.mulVec_add, vecInner_add_left, vecInner_add_right, vecInner_add_right]
        have hsym : vecInner b (E.mulVec a) = star (vecInner a (E.mulVec b)) := by
          rw [vecInner_conj_symm]
          calc vecInner b (E.mulVec a) = vecInner b (Eᴴ.mulVec a) := by rw [hE_psd.isHermitian.eq]
            _ = vecInner (E.mulVec b) a := (vecInner_mulVec_left E b a).symm
        rw [hsym]
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      linarith
    have h1mE_ge : (1 - ε) * vecNormSq a - 2 * Real.sqrt ε * vecNorm a * vecNorm b ≤
        (vecInner x ((1 - E).mulVec x)).re := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, vecInner_self, Complex.sub_re,
          Complex.ofReal_re, hnorm_split]
      linarith
    have h2ab : 2 * vecNorm a * vecNorm b ≤ vecNormSq a + vecNormSq b := by
      have : 0 ≤ (vecNorm a - vecNorm b) ^ 2 := sq_nonneg _
      have ha2 := vecNorm_sq a; have hb2 := vecNorm_sq b
      nlinarith
    have hG_eval : (vecInner x (G.mulVec x)).re =
        (vecInner x (H₀.mulVec x)).re + t * (vecInner x ((1 - E).mulVec x)).re := by
      dsimp only [G]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecInner_add_right, vecInner_smul_right, Complex.add_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hH₀_a := hH₀_quad_in a ha_in
    have hH₀_b := hH₀_quad_out b hb_out
    have hna := vecNormSq_nonneg a; have hnb := vecNormSq_nonneg b
    have h_tw : Δ ≤ t - w := by dsimp [t]; linarith
    have h_cross_term : 2 * (t * Real.sqrt ε) * vecNorm a * vecNorm b ≤
        (t * Real.sqrt ε) * (vecNormSq a + vecNormSq b) := by
      have hnn : 0 ≤ t * Real.sqrt ε := mul_nonneg ht_pos.le (Real.sqrt_nonneg _)
      nlinarith
    rw [hG_eval, hH₀_x, hnorm_split]
    nlinarith
  -- Upper bound on ⟨Ψ, G Ψ⟩ ≤ t ε
  have hG_Ψ_vec : G.mulVec Ψ = (t : ℂ) • ((1 - E).mulVec Ψ) := by
    dsimp [G]; rw [Matrix.add_mulVec, hH₀_Ψ, zero_add, Matrix.smul_mulVec]
  have hΨ_energy : (vecInner Ψ (G.mulVec Ψ)).re ≤ t * ε := by
    rw [hG_Ψ_vec, vecInner_smul_right, Matrix.sub_mulVec, Matrix.one_mulVec,
        vecInner_sub_right, vecInner_self, hΨ_unit]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re]
    nlinarith
  have hΨ_norm_G : vecNorm (G.mulVec Ψ) ≤ t * Real.sqrt ε := by
    have h1mE_psd : (1 - E).PosSemidef := hE_le
    have h1mE_le1 : MatrixLe (1 - E) 1 := by
      unfold MatrixLe
      have : (1 : Matrix (α × Fin D) (α × Fin D) ℂ) - (1 - E) = E := by abel
      rw [this]; exact hE_psd
    have hsq := contraction_sq_le h1mE_psd h1mE_le1 Ψ
    have hq_le : (vecInner Ψ ((1 - E).mulVec Ψ)).re ≤ ε := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, vecInner_self, hΨ_unit,
          Complex.sub_re, Complex.ofReal_re]
      linarith
    rw [hG_Ψ_vec]
    have h1 : vecNorm ((t : ℂ) • (1 - E).mulVec Ψ) ^ 2 ≤ (t * Real.sqrt ε) ^ 2 := by
      rw [vecNorm_sq, vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          mul_pow, Real.sq_sqrt hε]
      exact mul_le_mul_of_nonneg_left (le_trans hsq hq_le) (sq_nonneg t)
    exact le_of_sq_le_sq h1 (mul_nonneg ht_pos.le (Real.sqrt_nonneg ε))
  have hμβ : t * ε < (3 / 4 : ℝ) * Δ := by linarith
  -- Apply Courant-Fischer ground state lemma
  obtain ⟨u, lam0, hG_gs, hlam0_le, hres, _⟩ :=
    hermitian_ground_state_of_gap hG_herm Ψ hΨ_unit (t * ε) ((3 / 4 : ℝ) * Δ) hΨ_energy hG_orth hμβ
  -- Lower bound on lam0 ≥ -t * √ε (so |lam0| ≤ t * √ε and gap ≥ 5Δ/8 ≥ Δ/2)
  have hlam0_ge : -(t * Real.sqrt ε) ≤ lam0 := by
    -- Write u = γ Ψ + x' with x' ⊥ Ψ
    let γ : ℂ := vecInner Ψ u
    let x' : α × Fin D → ℂ := u - γ • Ψ
    have hx'_orth : vecInner Ψ x' = 0 := by
      dsimp [x', γ]; rw [vecInner_sub_right, vecInner_smul_right, vecInner_self, hΨ_unit]; simp
    have hu_split : u = γ • Ψ + x' := by dsimp [x']; abel
    have hnorm_u : ‖γ‖ ^ 2 + vecNormSq x' = 1 := by
      have h1 : vecNormSq u = vecNormSq (γ • Ψ) + vecNormSq x' := by
        conv_lhs => rw [hu_split]
        rw [vecNormSq_add, vecInner_smul_left, hx'_orth, mul_zero]; simp
      rw [vecNormSq_smul, hΨ_unit, mul_one, hG_gs.unit] at h1
      linarith
    have hγ_le1 : ‖γ‖ ≤ 1 := by
      have h1 : ‖γ‖ ^ 2 ≤ 1 := by linarith [vecNormSq_nonneg x']
      have h2 : ‖γ‖ ^ 2 ≤ 1 ^ 2 := by simpa using h1
      exact le_of_sq_le_sq h2 zero_le_one
    have hlam0_eq : lam0 = (vecInner u (G.mulVec u)).re := by
      rw [hG_gs.eig, vecInner_smul_right, vecInner_self, hG_gs.unit]; simp
    have hexp : (vecInner u (G.mulVec u)).re =
        ‖γ‖ ^ 2 * (vecInner Ψ (G.mulVec Ψ)).re +
        2 * (star γ * vecInner (G.mulVec Ψ) x').re +
        (vecInner x' (G.mulVec x')).re := by
      conv_lhs => rw [hu_split]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, vecInner_add_left, vecInner_add_right,
          vecInner_add_right, vecInner_smul_left, vecInner_smul_left, vecInner_smul_right,
          vecInner_smul_right]
      have h1 : star γ * (γ * vecInner Ψ (G.mulVec Ψ)) =
          ((‖γ‖ ^ 2 : ℝ) : ℂ) * vecInner Ψ (G.mulVec Ψ) := by
        have hnc : γ * star γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc star γ * (γ * vecInner Ψ (G.mulVec Ψ))
            = (γ * star γ) * vecInner Ψ (G.mulVec Ψ) := by ring
          _ = ((‖γ‖ ^ 2 : ℝ) : ℂ) * vecInner Ψ (G.mulVec Ψ) := by rw [hnc]
      have h2 : vecInner Ψ (G.mulVec x') = vecInner (G.mulVec Ψ) x' := by
        rw [vecInner_mulVec_left, hG_herm.eq]
      have h3 : vecInner x' (G.mulVec Ψ) = star (vecInner (G.mulVec Ψ) x') :=
        (vecInner_conj_symm _ _).symm
      rw [h1, h2, h3]
      have h4 : γ * star (vecInner (G.mulVec Ψ) x') = star (star γ * vecInner (G.mulVec Ψ) x') := by
        simp
      rw [h4]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.star_def, Complex.conj_re]
      ring
    have hΨGΨ_nn : 0 ≤ (vecInner Ψ (G.mulVec Ψ)).re := by
      rw [hG_Ψ_vec, vecInner_smul_right]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg ht_pos.le (posSemidef_quad_nonneg hE_le Ψ)
    have hcross_bd : |(star γ * vecInner (G.mulVec Ψ) x').re| ≤ t * Real.sqrt ε * vecNorm x' := by
      have h1 : |(star γ * vecInner (G.mulVec Ψ) x').re| ≤ ‖γ‖ * ‖vecInner (G.mulVec Ψ) x'‖ := by
        have ha := Complex.abs_re_le_norm (star γ * vecInner (G.mulVec Ψ) x')
        rw [norm_mul, norm_star] at ha
        exact ha
      have h2 := vecInner_cauchy_schwarz (G.mulVec Ψ) x'
      have h3 : ‖γ‖ * ‖vecInner (G.mulVec Ψ) x'‖ ≤ 1 * (t * Real.sqrt ε * vecNorm x') := by
        apply mul_le_mul hγ_le1 (le_trans h2 (mul_le_mul_of_nonneg_right hΨ_norm_G (vecNorm_nonneg _)))
          (norm_nonneg _) zero_le_one
      linarith
    have hx'_ge := hG_orth x' hx'_orth
    have hquad_lo : -2 * (t * Real.sqrt ε) * vecNorm x' + (3 / 4 : ℝ) * Δ * vecNorm x' ^ 2 ≤ lam0 := by
      rw [hlam0_eq, hexp, vecNorm_sq]
      have h1 : 0 ≤ ‖γ‖ ^ 2 * (vecInner Ψ (G.mulVec Ψ)).re := mul_nonneg (sq_nonneg _) hΨGΨ_nn
      linarith [(abs_le.mp hcross_bd).1]
    -- Complete the square: -2 a y + b y^2 ≥ -a^2 / b where a = t √ε, b = 3Δ/4
    have hcsq : -((t * Real.sqrt ε) ^ 2 / ((3 / 4 : ℝ) * Δ)) ≤
        -2 * (t * Real.sqrt ε) * vecNorm x' + (3 / 4 : ℝ) * Δ * vecNorm x' ^ 2 := by
      have hb_pos : 0 < (3 / 4 : ℝ) * Δ := by positivity
      have hsq_nn : 0 ≤ ((3 / 4 : ℝ) * Δ * vecNorm x' - (t * Real.sqrt ε)) ^ 2 := sq_nonneg _
      have h1 := div_nonneg hsq_nn hb_pos.le
      have h2 : ((3 / 4 : ℝ) * Δ * vecNorm x' - t * Real.sqrt ε) ^ 2 / ((3 / 4 : ℝ) * Δ) =
          (3 / 4 : ℝ) * Δ * vecNorm x' ^ 2 - 2 * (t * Real.sqrt ε) * vecNorm x' +
          (t * Real.sqrt ε) ^ 2 / ((3 / 4 : ℝ) * Δ) := by
        field_simp [hb_pos.ne']; ring
      linarith
    have hfrac : (t * Real.sqrt ε) ^ 2 / ((3 / 4 : ℝ) * Δ) ≤ t * Real.sqrt ε := by
      have hb_pos : 0 < (3 / 4 : ℝ) * Δ := by positivity
      rw [div_le_iff₀ hb_pos]
      have hnn : 0 ≤ t * Real.sqrt ε := mul_nonneg ht_pos.le (Real.sqrt_nonneg _)
      nlinarith
    linarith
  have hgap_ge : Δ / 2 ≤ (3 / 4 : ℝ) * Δ - lam0 := by linarith
  refine ⟨u, lam0, ?_, ?_⟩
  · -- Weaken gap from (3/4 Δ - lam0) to Δ/2
    refine ⟨hG_gs.h_herm, hG_gs.unit, hG_gs.eig, ?_⟩
    have hL1 : (((Δ / 2 : ℝ) : ℂ) • (1 - ketBra u u)).IsHermitian := by
      have h1 := Matrix.isHermitian_one.sub (ketBra_isHermitian u)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1.eq]
    have hR : (G - (lam0 : ℂ) • 1).IsHermitian := by
      have h1 : ((lam0 : ℂ) • (1 : Matrix (α × Fin D) (α × Fin D) ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      exact hG_herm.sub h1
    have hL2 : ((((3 / 4 : ℝ) * Δ - lam0 : ℝ) : ℂ) • (1 - ketBra u u)).IsHermitian := by
      have h1 := Matrix.isHermitian_one.sub (ketBra_isHermitian u)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1.eq]
    rw [matrixLe_iff_quad hL1 hR]
    intro x
    have hq := (matrixLe_iff_quad hL2 hR).mp hG_gs.gap x
    have h1mP_nn : 0 ≤ (vecInner x ((1 - ketBra u u).mulVec x)).re := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, vecInner_self, vecInner_ketBra,
          ← vecInner_conj_symm u x, Complex.star_def, mul_comm (starRingEnd ℂ (vecInner u x)),
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcs := vecInner_cauchy_schwarz_sq u x
      rw [hG_gs.unit, one_mul] at hcs
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    have he1 : (vecInner x ((((Δ / 2 : ℝ) : ℂ) • (1 - ketBra u u)).mulVec x)).re =
        (Δ / 2) * (vecInner x ((1 - ketBra u u).mulVec x)).re := by
      rw [Matrix.smul_mulVec, vecInner_smul_right]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have he2 : (vecInner x (((((3 / 4 : ℝ) * Δ - lam0 : ℝ) : ℂ) • (1 - ketBra u u)).mulVec x)).re =
        ((3 / 4 : ℝ) * Δ - lam0) * (vecInner x ((1 - ketBra u u).mulVec x)).re := by
      rw [Matrix.smul_mulVec, vecInner_smul_right]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [he2] at hq
    rw [he1]
    nlinarith
  · -- Trace distance bound ≤ 4 t √ε / Δ
    have hres_norm : vecNorm (G.mulVec Ψ - (lam0 : ℂ) • Ψ) ≤ 2 * t * Real.sqrt ε := by
      have hsub : G.mulVec Ψ - (lam0 : ℂ) • Ψ = G.mulVec Ψ + (-(lam0 : ℂ)) • Ψ := by
        ext i; simp [sub_eq_add_neg]
      rw [hsub]
      have htri := vecNorm_add_le (G.mulVec Ψ) ((-(lam0 : ℂ)) • Ψ)
      have h2 : vecNorm ((-(lam0 : ℂ)) • Ψ) = |lam0| := by
        unfold vecNorm
        rw [vecNormSq_smul, hΨ_unit, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            Real.sqrt_sq (abs_nonneg lam0)]
      have hlam_abs : |lam0| ≤ t * Real.sqrt ε := by
        rw [abs_le]
        exact ⟨hlam0_ge, le_trans hlam0_le (mul_le_mul_of_nonneg_left hε_le_sqrt ht_pos.le)⟩
      linarith
    have hptd_nn : 0 ≤ pureTraceDist u Ψ := Real.sqrt_nonneg _
    have h1 : (Δ / 2) * pureTraceDist u Ψ ≤ 2 * t * Real.sqrt ε := by
      have h2 : (Δ / 2) * pureTraceDist u Ψ ≤ ((3 / 4 : ℝ) * Δ - lam0) * pureTraceDist u Ψ :=
        mul_le_mul_of_nonneg_right hgap_ge hptd_nn
      linarith
    rw [le_div_iff₀ hΔ]
    have hmul : (2 : ℝ) * ((Δ / 2) * pureTraceDist u Ψ) ≤ (2 : ℝ) * (2 * t * Real.sqrt ε) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hL : (2 : ℝ) * ((Δ / 2) * pureTraceDist u Ψ) = pureTraceDist u Ψ * Δ := by ring
    have hR : (2 : ℝ) * (2 * t * Real.sqrt ε) = 4 * t * Real.sqrt ε := by ring
    rw [hL, hR] at hmul
    exact hmul

end QuantumStorageAreaLaw
