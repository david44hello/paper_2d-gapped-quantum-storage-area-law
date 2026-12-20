-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Proofs.MatrixCore

/-!
# Proof of Lemma 4.2 (Exact exterior pin)

Unconditional finite-dimensional construction of the orthogonal projection $E$ on
$\mathcal{H}_{\Lambda \setminus Q} \otimes \mathcal{H}_F$ for an exact erasure-correctable
subset $Q \subseteq \Lambda$, proving commutation with $P \otimes I_F$, restriction to
$|\Psi\rangle\langle\Psi|$, and the spectral gap $\ge \Delta$ of
$G = H \otimes I_F + \Delta(I - I_Q \otimes E)$ when $w = 0$.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

private lemma vecInner_mulVec_left_rect_ep {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (u : β → ℂ) (v : α → ℂ) :
    vecInner (A.mulVec u) v = vecInner u (Aᴴ.mulVec v) := by
  simp only [vecInner_eq_dotProduct, star_mulVec, dotProduct_mulVec]

private lemma embedExtOp_isOrthProj {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] (Q : Finset Λ)
    {E : Matrix (Config {z : Λ // z ∉ Q} q × F) (Config {z : Λ // z ∉ Q} q × F) ℂ}
    (hE : IsOrthProj E) : IsOrthProj (embedExtOp Q E) := by
  constructor
  · ext ⟨x, a⟩ ⟨y, b⟩
    simp only [embedExtOp, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : (∀ z ∈ Q, y z = x z) ↔ (∀ z ∈ Q, x z = y z) :=
      ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
    by_cases hxy : ∀ z ∈ Q, x z = y z
    · have hyx := hiff.mpr hxy
      rw [ite_eq_left_iff.mpr (fun h => absurd hxy h), ite_eq_left_iff.mpr (fun h => absurd hyx h)]
      exact congr_fun (congr_fun hE.1.eq _) _
    · have hyx : ¬(∀ z ∈ Q, y z = x z) := fun h => hxy (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxy), ite_eq_right_iff.mpr (fun h => absurd h hyx), star_zero]
  · ext ⟨x, a⟩ ⟨y, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    let e : Config Q q × Config {z : Λ // z ∉ Q} q ≃ Config Λ q := {
      toFun := fun p => mergeCfg Q p.1 p.2
      invFun := fun z => (fun w => z w.1, fun w => z w.1)
      left_inv := fun ⟨cQ, cE⟩ => by ext w <;> simp [mergeCfg, w.2]
      right_inv := fun z => by funext w; dsimp only; unfold mergeCfg; split_ifs <;> rfl
    }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    let cQ_x : Config Q q := fun w => x w.1
    rw [Finset.sum_eq_single cQ_x]
    · by_cases hxy : ∀ z ∈ Q, x z = y z
      · have hE2 := congr_fun (congr_fun hE.2 (fun z => x z.1, a)) (fun z => y z.1, b)
        simp only [Matrix.mul_apply, Fintype.sum_prod_type] at hE2
        dsimp only [embedExtOp, Matrix.of_apply]
        rw [ite_eq_left_iff.mpr (fun h => absurd hxy h), ← hE2]
        refine Finset.sum_congr rfl (fun cE _ => Finset.sum_congr rfl (fun f _ => ?_))
        have h1 : ∀ z ∈ Q, x z = mergeCfg Q cQ_x cE z := fun z hz => by simp [mergeCfg, hz, cQ_x]
        have h2 : ∀ z ∈ Q, mergeCfg Q cQ_x cE z = y z := fun z hz => by
          rw [← h1 z hz]; exact hxy z hz
        have hr : (fun z : {z : Λ // z ∉ Q} => mergeCfg Q cQ_x cE z.1) = cE := by
          funext z; simp [mergeCfg, z.2]
        change (if ∀ z ∈ Q, x z = mergeCfg Q cQ_x cE z then
            E (fun z => x z.1, a) (fun z => mergeCfg Q cQ_x cE z.1, f) else 0) *
          (if ∀ z ∈ Q, mergeCfg Q cQ_x cE z = y z then
            E (fun z => mergeCfg Q cQ_x cE z.1, f) (fun z => y z.1, b) else 0) =
          E (fun z => x z.1, a) (cE, f) * E (cE, f) (fun z => y z.1, b)
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
            ite_eq_left_iff.mpr (fun h => absurd h2 h), hr]
      · dsimp only [embedExtOp, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hxy)]
        refine Finset.sum_eq_zero (fun cE _ => Finset.sum_eq_zero (fun f _ => ?_))
        have h1 : ∀ z ∈ Q, x z = mergeCfg Q cQ_x cE z := fun z hz => by simp [mergeCfg, hz, cQ_x]
        have h2 : ¬(∀ z ∈ Q, mergeCfg Q cQ_x cE z = y z) := fun h =>
          hxy (fun z hz => (h1 z hz).trans (h z hz))
        change (if ∀ z ∈ Q, x z = mergeCfg Q cQ_x cE z then _ else 0) *
          (if ∀ z ∈ Q, mergeCfg Q cQ_x cE z = y z then _ else 0) = 0
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · intro cQ' _ hcQ'
      refine Finset.sum_eq_zero (fun cE _ => Finset.sum_eq_zero (fun f _ => ?_))
      have h1 : ¬(∀ z ∈ Q, x z = mergeCfg Q cQ' cE z) := by
        intro h; apply hcQ'; funext z
        have hz := h z.1 z.2
        simpa [mergeCfg, z.2, cQ_x] using hz.symm
      change (if ∀ z ∈ Q, x z = mergeCfg Q cQ' cE z then _ else 0) * _ = 0
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ cQ_x) h

set_option maxHeartbeats 800000 in
theorem lem_4_2_exact_pin_proof
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (hD : 1 ≤ D) (H P : SpinOp Λ q) (Δ : ℝ)
    (V : Matrix (Config Λ q) (Fin D) ℂ) (Q : Finset Λ)
    (hBand : HasGappedBand H P 0 0 Δ D)
    (hΔ : 0 < Δ)
    (hIso : RangeIsometry V P)
    (hCorr : IsCorrectable P Q) :
    ∃ E : Matrix (Config {z : Λ // z ∉ Q} q × Fin D)
                 (Config {z : Λ // z ∉ Q} q × Fin D) ℂ,
      let E_full := embedExtOp Q E
      let PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
      let Ψ := purifiedState V
      IsOrthProj E ∧
      E_full * PF = PF * E_full ∧
      PF * E_full * PF = ketBra Ψ Ψ ∧
      HasUniqueGroundState (H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + (Δ : ℂ) • (1 - E_full)) Ψ 0 Δ := by
  dsimp only
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  let α₀ : Fin D := ⟨0, hD⟩
  -- Define reduced state ρ_Q on Config Q q for column α₀:
  -- ρ_Q c₁ c₂ = ∑ y, V (mergeCfg Q c₁ y) α₀ * star (V (mergeCfg Q c₂ y) α₀)
  let vtilde : Config Q q → Fin D → (Config {z : Λ // z ∉ Q} q → ℂ) :=
    fun c α y => V (mergeCfg Q c y) α
  let ρQ : Matrix (Config Q q) (Config Q q) ℂ :=
    Matrix.of (fun c₁ c₂ => ∑ y : Config {z : Λ // z ∉ Q} q, vtilde c₁ α₀ y * star (vtilde c₂ α₀ y))
  have hρQ_psd : ρQ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u => ?_⟩
    · ext c₁ c₂
      simp only [ρQ, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star, mul_comm]
    · have hsum : star u ⬝ᵥ ρQ.mulVec u =
          ∑ y : Config {z : Λ // z ∉ Q} q,
            ((‖∑ c : Config Q q, star (vtilde c α₀ y) * u c‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, ρQ, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        -- Swap to outer sum over y
        have h1 : ∀ c₁ : Config Q q,
            ∑ c₂ : Config Q q, star (u c₁) * ((∑ y, vtilde c₁ α₀ y * star (vtilde c₂ α₀ y)) * u c₂) =
            ∑ y : Config {z : Λ // z ∉ Q} q,
              ∑ c₂ : Config Q q, (star (u c₁) * vtilde c₁ α₀ y) * (star (vtilde c₂ α₀ y) * u c₂) := by
          intro c₁
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun c₂ _ => by ring))
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hfac : ∑ c₁ : Config Q q, ∑ c₂ : Config Q q,
            (star (u c₁) * vtilde c₁ α₀ y) * (star (vtilde c₂ α₀ y) * u c₂) =
            (∑ c₁ : Config Q q, star (u c₁) * vtilde c₁ α₀ y) *
            (∑ c₂ : Config Q q, star (vtilde c₂ α₀ y) * u c₂) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun c₁ _ => (Finset.mul_sum _ _ _).symm)
        rw [hfac]
        have hconj : ∑ c₁ : Config Q q, star (u c₁) * vtilde c₁ α₀ y =
            star (∑ c₂ : Config Q q, star (vtilde c₂ α₀ y) * u c₂) := by
          rw [star_sum]; refine Finset.sum_congr rfl (fun c _ => by simp [mul_comm])
        rw [hconj, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum]
      exact Finset.sum_nonneg (fun y _ => by
        rw [Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨sq_nonneg _, rfl⟩)
  -- Key correctability identity: vecInner (vtilde c₁ α) (vtilde c₂ β) = if α = β then ρQ c₂ c₁ else 0
  have hcorr_inner : ∀ (c₁ c₂ : Config Q q) (α β : Fin D),
      vecInner (vtilde c₁ α) (vtilde c₂ β) = if α = β then ρQ c₂ c₁ else 0 := by
    intro c₁ c₂
    let O : SpinOp Q q := Matrix.single c₁ c₂ 1
    obtain ⟨c, hc⟩ := hCorr O
    have hVOV : Vᴴ * embedOp Q O * V = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have hPV : P * V = V := by rw [← hIso.range_eq, Matrix.mul_assoc, hIso.iso, Matrix.mul_one]
      have hVP : Vᴴ * P = Vᴴ := by
        have := congr_arg Matrix.conjTranspose hPV
        rwa [Matrix.conjTranspose_mul, hBand.p_proj.1.eq] at this
      calc Vᴴ * embedOp Q O * V
          = (Vᴴ * P) * embedOp Q O * (P * V) := by rw [hVP, hPV]
        _ = Vᴴ * (P * embedOp Q O * P) * V := by simp [Matrix.mul_assoc]
        _ = Vᴴ * (c • P) * V := by rw [hc]
        _ = c • ((Vᴴ * P) * V) := by simp [Matrix.mul_smul, Matrix.smul_mul]
        _ = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by rw [hVP, hIso.iso]
    -- Compute (Vᴴ * embedOp Q O * V) α β = vecInner (vtilde c₁ α) (vtilde c₂ β)
    have hentry : ∀ α β : Fin D, (Vᴴ * embedOp Q O * V) α β = vecInner (vtilde c₁ α) (vtilde c₂ β) := by
      intro α β
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      let e : Config Q q × Config {z : Λ // z ∉ Q} q ≃ Config Λ q := {
        toFun := fun p => mergeCfg Q p.1 p.2
        invFun := fun x => (fun z => x z.1, fun z => x z.1)
        left_inv := fun ⟨cQ, cE⟩ => by ext z <;> simp [mergeCfg, z.2]
        right_inv := fun x => by funext z; dsimp only; unfold mergeCfg; split_ifs <;> rfl
      }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hinner : ∀ (cQ₂ : Config Q q) (cE₂ : Config {z : Λ // z ∉ Q} q),
          (∑ x : Config Λ q, star (V x α) * embedOp Q O x (mergeCfg Q cQ₂ cE₂)) =
          if cQ₂ = c₂ then star (vtilde c₁ α cE₂) else 0 := by
        intro cQ₂ cE₂
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single cE₂]
          · change star (V (mergeCfg Q c₁ cE₂) α) * embedOp Q O (mergeCfg Q c₁ cE₂) (mergeCfg Q cQ₂ cE₂) =
              if cQ₂ = c₂ then star (vtilde c₁ α cE₂) else 0
            dsimp only [embedOp, Matrix.of_apply]
            have hcond : ∀ z, z ∉ Q → mergeCfg Q c₁ cE₂ z = mergeCfg Q cQ₂ cE₂ z :=
              fun z hz => by simp [mergeCfg, hz]
            rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
            have hr1 : (fun z : Q => mergeCfg Q c₁ cE₂ z.1) = c₁ := by funext z; simp [mergeCfg, z.2]
            have hr2 : (fun z : Q => mergeCfg Q cQ₂ cE₂ z.1) = cQ₂ := by funext z; simp [mergeCfg, z.2]
            rw [hr1, hr2]
            dsimp only [O, Matrix.single, Matrix.of_apply]
            by_cases h2 : cQ₂ = c₂
            · subst h2; simp [vtilde]
            · have hne : ¬(c₁ = c₁ ∧ c₂ = cQ₂) := fun ⟨_, h⟩ => h2 h.symm
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
                  ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
          · intro cE₁ _ hcE₁
            change star (V (mergeCfg Q c₁ cE₁) α) * embedOp Q O (mergeCfg Q c₁ cE₁) (mergeCfg Q cQ₂ cE₂) = 0
            dsimp only [embedOp, Matrix.of_apply]
            have hnot : ¬(∀ z, z ∉ Q → mergeCfg Q c₁ cE₁ z = mergeCfg Q cQ₂ cE₂ z) := by
              intro h; apply hcE₁; funext z
              have hz := h z.1 z.2; simpa [mergeCfg, z.2] using hz
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
          · intro h; exact absurd (Finset.mem_univ cE₂) h
        · intro cQ₁ _ hcQ₁
          refine Finset.sum_eq_zero (fun cE₁ _ => ?_)
          change star (V (mergeCfg Q cQ₁ cE₁) α) * embedOp Q O (mergeCfg Q cQ₁ cE₁) (mergeCfg Q cQ₂ cE₂) = 0
          dsimp only [embedOp, Matrix.of_apply]
          by_cases hcond : ∀ z, z ∉ Q → mergeCfg Q cQ₁ cE₁ z = mergeCfg Q cQ₂ cE₂ z
          · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
            have hr1 : (fun z : Q => mergeCfg Q cQ₁ cE₁ z.1) = cQ₁ := by funext z; simp [mergeCfg, z.2]
            rw [hr1]
            dsimp only [O, Matrix.single, Matrix.of_apply]
            have hne : ¬(c₁ = cQ₁ ∧ c₂ = fun z => mergeCfg Q cQ₂ cE₂ z.1) := fun ⟨h, _⟩ => hcQ₁ h.symm
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), mul_zero]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      simp_rw [show ∀ p : Config Q q × Config {z : Λ // z ∉ Q} q,
          (∑ x : Config Λ q, star (V x α) * embedOp Q O x (e p)) * V (e p) β =
          (if p.1 = c₂ then star (vtilde c₁ α p.2) else 0) * vtilde p.1 β p.2 from
        fun ⟨cQ₂, cE₂⟩ => congr_arg (· * vtilde cQ₂ β cE₂) (hinner cQ₂ cE₂)]
      rw [Finset.sum_eq_single c₂]
      · simp [vecInner]
      · intro cQ₂ _ hcQ₂; refine Finset.sum_eq_zero (fun _ _ => by simp [hcQ₂])
      · intro h; exact absurd (Finset.mem_univ c₂) h
    have hc_eq : c = ρQ c₂ c₁ := by
      have h0 := congr_fun (congr_fun hVOV α₀) α₀
      rw [hentry α₀ α₀] at h0
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
      rw [← h0]
      unfold vecInner ρQ
      simp [Matrix.of_apply, mul_comm]
    intro α β
    have hab := congr_fun (congr_fun hVOV α) β
    rw [hentry α β, hc_eq] at hab
    simpa [Matrix.smul_apply, Matrix.one_apply] using hab
  -- Spectral decomposition of ρQ
  have hρQ_herm := hρQ_psd.isHermitian
  let eQ : Config Q q → (Config Q q → ℂ) := fun j => ⇑(hρQ_herm.eigenvectorBasis j)
  let pQ : Config Q q → ℝ := hρQ_herm.eigenvalues
  have hpQ_nn : ∀ j, 0 ≤ pQ j := hρQ_psd.eigenvalues_nonneg
  have heQ_ortho : ∀ j k, vecInner (eQ j) (eQ k) = if j = k then 1 else 0 := by
    intro j k
    have h := hρQ_herm.eigenvectorBasis.inner_eq_ite j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [vecInner, dotProduct, mul_comm, eQ] using h
  -- w_j,α(y) = ∑ c, star (eQ j c) * vtilde c α y
  let w : Config Q q → Fin D → (Config {z : Λ // z ∉ Q} q → ℂ) :=
    fun j α y => ∑ c : Config Q q, star (eQ j c) * vtilde c α y
  have hw_inner : ∀ k j α β,
      vecInner (w k α) (w j β) = if α = β ∧ k = j then (pQ j : ℂ) else 0 := by
    intro k j α β
    unfold vecInner
    have hexp : ∑ y : Config {z : Λ // z ∉ Q} q, star (w k α y) * w j β y =
        ∑ c₁ : Config Q q, ∑ c₂ : Config Q q,
          (eQ k c₁ * star (eQ j c₂)) * vecInner (vtilde c₁ α) (vtilde c₂ β) := by
      dsimp only [w]
      have h1 : ∀ y, star (∑ c₁, star (eQ k c₁) * vtilde c₁ α y) * (∑ c₂, star (eQ j c₂) * vtilde c₂ β y) =
          ∑ c₁, ∑ c₂, (eQ k c₁ * star (eQ j c₂)) * (star (vtilde c₁ α y) * vtilde c₂ β y) := by
        intro y
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun c₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c₂ _ => by simp; ring)
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c₂ _ => ?_)
      rw [← Finset.mul_sum]; rfl
    rw [hexp]
    simp_rw [hcorr_inner]
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte, true_and]
      have hquad : ∑ c₁ : Config Q q, ∑ c₂ : Config Q q, (eQ k c₁ * star (eQ j c₂)) * ρQ c₂ c₁ =
          vecInner (eQ j) (ρQ.mulVec (eQ k)) := by
        rw [Finset.sum_comm]
        unfold vecInner Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl (fun c₂ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c₁ _ => by ring)
      rw [hquad]
      have heig_k : ρQ.mulVec (eQ k) = (pQ k : ℂ) • eQ k := hρQ_herm.mulVec_eigenvectorBasis k
      rw [heig_k, vecInner_smul_right, heQ_ortho j k]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := fun h => hkj h.symm
        simp [hkj, hjk]
    · simp [hαβ]
  -- Define χ_j(y, α) = if pQ j = 0 then 0 else (√D * √(pQ j))⁻¹ * w j α y
  let χ : Config Q q → (Config {z : Λ // z ∉ Q} q × Fin D → ℂ) :=
    fun j p => if pQ j = 0 then 0 else
      ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (pQ j) : ℂ))⁻¹ * w j p.2 p.1
  have hχ_ortho : ∀ k j, vecInner (χ k) (χ j) = if k = j ∧ pQ j ≠ 0 then 1 else 0 := by
    intro k j
    by_cases hpk : pQ k = 0
    · have h0 : χ k = 0 := by funext p; simp [χ, hpk]
      rw [h0]; unfold vecInner; simp only [Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero]
      by_cases hkj : k = j
      · subst hkj; simp [hpk]
      · simp [hkj]
    · by_cases hpj : pQ j = 0
      · have h0 : χ j = 0 := by funext p; simp [χ, hpj]
        rw [h0]; unfold vecInner; simp [hpj]
      · unfold vecInner
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hterm : ∀ α : Fin D,
            ∑ y : Config {z : Λ // z ∉ Q} q, star (χ k (y, α)) * χ j (y, α) =
            star ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (pQ k) : ℂ))⁻¹ *
            ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (pQ j) : ℂ))⁻¹ *
            vecInner (w k α) (w j α) := by
          intro α
          dsimp only [χ]
          simp_rw [ite_eq_right_iff.mpr (fun h => absurd h hpk),
                   ite_eq_right_iff.mpr (fun h => absurd h hpj)]
          unfold vecInner
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by simp only [star_mul']; ring)
        simp_rw [hterm, hw_inner]
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, and_self, ne_eq, hpk, not_false_eq_true]
          have hp_pos : 0 < pQ k := lt_of_le_of_ne (hpQ_nn k) (Ne.symm hpj)
          have hsc : star ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (pQ k) : ℂ))⁻¹ *
              ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (pQ k) : ℂ))⁻¹ * (pQ k : ℂ) = (D : ℂ)⁻¹ := by
            have hDne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hDpos).ne'
            have hpne : (Real.sqrt (pQ k) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp_pos).ne'
            have h1 : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = (D : ℂ) := by
              have : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = ((Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) : ℝ) : ℂ) := by
                push_cast; rfl
              rw [this, Real.mul_self_sqrt hDpos.le]; norm_cast
            have h2 : (Real.sqrt (pQ k) : ℂ) * (Real.sqrt (pQ k) : ℂ) = (pQ k : ℂ) := by
              have : (Real.sqrt (pQ k) : ℂ) * (Real.sqrt (pQ k) : ℂ) = ((Real.sqrt (pQ k) * Real.sqrt (pQ k) : ℝ) : ℂ) := by
                push_cast; rfl
              rw [this, Real.mul_self_sqrt hp_pos.le]
            rw [Complex.star_def, map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
            field_simp [hDne, hpne]
            rw [sq, sq, h1, h2]; ring
          simp_rw [hsc]
          simp [show (D : ℂ) ≠ 0 by exact_mod_cast hDpos.ne']
        · simp [hkj]
  -- Define E = ∑ j, |χ j⟩⟨χ j|
  let E : Matrix (Config {z : Λ // z ∉ Q} q × Fin D) (Config {z : Λ // z ∉ Q} q × Fin D) ℂ :=
    ∑ j : Config Q q, ketBra (χ j) (χ j)
  have hE_proj : IsOrthProj E := by
    constructor
    · dsimp [E]; rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl (fun j _ => (ketBra_isHermitian (χ j)).eq)
    · dsimp [E]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      have hterm : ∀ j, ketBra (χ k) (χ k) * ketBra (χ j) (χ j) =
          if k = j ∧ pQ j ≠ 0 then ketBra (χ k) (χ k) else 0 := by
        intro j
        ext p r
        simp only [Matrix.mul_apply, ketBra, Matrix.of_apply]
        have hsum : ∑ s, χ k p * star (χ k s) * (χ j s * star (χ j r)) =
            (χ k p * star (χ j r)) * vecInner (χ k) (χ j) := by
          unfold vecInner; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => by ring)
        rw [hsum, hχ_ortho k j]
        split_ifs with h
        · rcases h with ⟨rfl, _⟩; simp
        · simp
      simp_rw [hterm]
      by_cases hpk : pQ k = 0
      · have h0 : χ k = 0 := by funext p; simp [χ, hpk]
        have hkb0 : ketBra (χ k) (χ k) = 0 := by ext p r; simp [ketBra, h0]
        rw [hkb0]
        refine Finset.sum_eq_zero (fun j _ => by
          split_ifs with h
          · exact absurd h.2 (by rw [← h.1]; exact not_not.mpr hpk)
          · rfl)
      · rw [Finset.sum_eq_single k]
        · simp [hpk]
        · intro j _ hjk; simp [hjk.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
  -- Key identity: (embedExtOp Q E) * PF = ketBra Ψ Ψ
  set E_full := embedExtOp Q E
  set PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  set Ψ := purifiedState V
  have hE_full_proj : IsOrthProj E_full := embedExtOp_isOrthProj Q hE_proj
  have hPF_proj : IsOrthProj PF := by
    refine ⟨?_, ?_⟩
    · dsimp [PF]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hBand.p_proj.1.eq, Matrix.conjTranspose_one]
    · dsimp [PF]; rw [← Matrix.mul_kronecker_mul, hBand.p_proj.2, Matrix.mul_one]
  -- Expand V (mergeCfg Q c y) α = ∑ j, eQ j c * w j α y
  have hV_expand : ∀ c y α, V (mergeCfg Q c y) α = ∑ j : Config Q q, eQ j c * w j α y := by
    intro c y α
    let u : Config Q q → ℂ := fun c' => V (mergeCfg Q c' y) α
    let eu : EuclideanSpace ℂ (Config Q q) := WithLp.toLp 2 u
    have hsum := hρQ_herm.eigenvectorBasis.sum_repr' eu
    have hc := congr_arg (fun z : EuclideanSpace ℂ (Config Q q) => z.ofLp c) hsum
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hc
    change eu.ofLp c = ∑ j, eQ j c * w j α y
    rw [← hc]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hin : inner ℂ (hρQ_herm.eigenvectorBasis j) eu = w j α y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      unfold w vtilde dotProduct
      refine Finset.sum_congr rfl (fun c' _ => ?_)
      change eu.ofLp c' * star ((hρQ_herm.eigenvectorBasis j).ofLp c') =
        star (eQ j c') * V (mergeCfg Q c' y) α
      exact mul_comm _ _
    rw [hin, mul_comm]
  -- Prove E_full.mulVec (V_α ⊗ |β⟩) = (if α = β then (√D)⁻¹ • Ψ else 0)
  have hE_on_basis : ∀ α β : Fin D,
      E_full.mulVec (fun p : Config Λ q × Fin D => if p.2 = β then V p.1 α else 0) =
      if α = β then ((Real.sqrt (D : ℝ) : ℂ)⁻¹) • Ψ else 0 := by
    intro α β
    funext ⟨x, b⟩
    let cQ_x : Config Q q := fun z => x z.1
    let cE_x : Config {z : Λ // z ∉ Q} q := fun z => x z.1
    have hx_merge : x = mergeCfg Q cQ_x cE_x := by
      funext z; dsimp only [cQ_x, cE_x]; unfold mergeCfg; split_ifs <;> rfl
    -- Compute (E_full.mulVec u) (x, b) = (E.mulVec (fun (y, f) => if f = β then V (mergeCfg Q cQ_x y) α else 0)) (cE_x, b)
    have hstep1 : E_full.mulVec (fun p : Config Λ q × Fin D => if p.2 = β then V p.1 α else 0) (x, b) =
        E.mulVec (fun p : Config {z : Λ // z ∉ Q} q × Fin D => if p.2 = β then V (mergeCfg Q cQ_x p.1) α else 0) (cE_x, b) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      let e : Config Q q × Config {z : Λ // z ∉ Q} q ≃ Config Λ q := {
        toFun := fun p => mergeCfg Q p.1 p.2
        invFun := fun z => (fun w => z w.1, fun w => z w.1)
        left_inv := fun ⟨cQ, cE⟩ => by ext w <;> simp [mergeCfg, w.2]
        right_inv := fun z => by funext w; dsimp only; unfold mergeCfg; split_ifs <;> rfl
      }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single cQ_x]
      · refine Finset.sum_congr rfl (fun cE _ => Finset.sum_congr rfl (fun f _ => ?_))
        change E_full (x, b) (mergeCfg Q cQ_x cE, f) * _ = E (cE_x, b) (cE, f) * _
        congr 1
        dsimp only [E_full, embedExtOp, Matrix.of_apply]
        have hcond : ∀ z ∈ Q, x z = mergeCfg Q cQ_x cE z := fun z hz => by simp [mergeCfg, hz, cQ_x]
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hr : (fun z : {z : Λ // z ∉ Q} => mergeCfg Q cQ_x cE z.1) = cE := by
          funext z; simp [mergeCfg, z.2]
        rw [hr]
      · intro cQ' _ hcQ'
        refine Finset.sum_eq_zero (fun cE _ => Finset.sum_eq_zero (fun f _ => ?_))
        change E_full (x, b) (mergeCfg Q cQ' cE, f) * _ = 0
        dsimp only [E_full, embedExtOp, Matrix.of_apply]
        have hnot : ¬(∀ z ∈ Q, x z = mergeCfg Q cQ' cE z) := by
          intro h; apply hcQ'; funext z
          have hz := h z.1 z.2; simpa [mergeCfg, z.2, cQ_x] using hz.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      · intro h; exact absurd (Finset.mem_univ cQ_x) h
    rw [hstep1]
    -- Expand E = ∑ j, |χ j⟩⟨χ j|
    dsimp only [E]
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    have hinner_j : ∀ j : Config Q q,
        vecInner (χ j) (fun p => if p.2 = β then V (mergeCfg Q cQ_x p.1) α else 0) =
        if α = β ∧ pQ j ≠ 0 then
          ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * (Real.sqrt (pQ j) : ℂ) * eQ j cQ_x
        else 0 := by
      intro j
      by_cases hpj : pQ j = 0
      · have h0 : χ j = 0 := by funext p; simp [χ, hpj]
        rw [h0]; unfold vecInner; simp [hpj]
      · unfold vecInner
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single β]
        · simp only [↓reduceIte]
          simp_rw [hV_expand cQ_x _ α]
          have hswap : ∑ y : Config {z : Λ // z ∉ Q} q,
              star (χ j (y, β)) * ∑ k : Config Q q, eQ k cQ_x * w k α y =
              ∑ k : Config Q q, eQ k cQ_x *
                (star ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (pQ j) : ℂ))⁻¹ * vecInner (w j β) (w k α)) := by
            have h1 : ∀ y, star (χ j (y, β)) * ∑ k, eQ k cQ_x * w k α y =
                ∑ k, eQ k cQ_x * (star ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (pQ j) : ℂ))⁻¹ * (star (w j β y) * w k α y)) := by
              intro y
              dsimp only [χ]
              rw [ite_eq_right_iff.mpr (fun h => absurd h hpj), Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => by simp only [star_mul']; ring)
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            unfold vecInner
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hswap]
          simp_rw [hw_inner]
          by_cases hαβ : α = β
          · subst hαβ
            simp only [ne_eq, hpj, not_false_eq_true, and_self, ↓reduceIte]
            rw [Finset.sum_eq_single j]
            · have hp_pos : 0 < pQ j := lt_of_le_of_ne (hpQ_nn j) (Ne.symm hpj)
              have hpne : (Real.sqrt (pQ j) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp_pos).ne'
              have hDne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hDpos).ne'
              have h2 : (Real.sqrt (pQ j) : ℂ) * (Real.sqrt (pQ j) : ℂ) = (pQ j : ℂ) := by
                have : (Real.sqrt (pQ j) : ℂ) * (Real.sqrt (pQ j) : ℂ) = ((Real.sqrt (pQ j) * Real.sqrt (pQ j) : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [this, Real.mul_self_sqrt hp_pos.le]
              rw [Complex.star_def, map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
              field_simp [hpne, hDne]
              calc eQ j cQ_x * (pQ j : ℂ) = eQ j cQ_x * ((Real.sqrt (pQ j) : ℂ) * (Real.sqrt (pQ j) : ℂ)) := by rw [h2]
                _ = eQ j cQ_x * (Real.sqrt (pQ j) : ℂ) ^ 2 := by ring
            · intro k _ hkj; simp [hkj.symm]
            · intro h; exact absurd (Finset.mem_univ j) h
          · simp only [hαβ, false_and, ↓reduceIte]
            refine Finset.sum_eq_zero (fun k _ => ?_)
            have hβα : β ≠ α := fun h => hαβ h.symm
            simp [hβα]
        · intro f _ hf; refine Finset.sum_eq_zero (fun _ _ => by simp [hf])
        · intro h; exact absurd (Finset.mem_univ β) h
    have hterm_j : ∀ j : Config Q q,
        (ketBra (χ j) (χ j)).mulVec (fun p => if p.2 = β then V (mergeCfg Q cQ_x p.1) α else 0) (cE_x, b) =
        if α = β then ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * (eQ j cQ_x * w j b cE_x) else 0 := by
      intro j
      rw [ketBra_mulVec, Pi.smul_apply, smul_eq_mul, hinner_j j]
      by_cases hαβ : α = β
      · subst hαβ
        simp only [↓reduceIte, true_and]
        by_cases hpj : pQ j = 0
        · simp only [ne_eq, hpj, not_true_eq_false, ↓reduceIte, zero_mul]
          -- When pQ j = 0, w j b = 0 since vecNormSq (w j b) = pQ j = 0!
          have hw0 : w j b = 0 := by
            apply (vecNormSq_eq_zero_iff (w j b)).mp
            have h1 : (vecNormSq (w j b) : ℂ) = vecInner (w j b) (w j b) := (vecInner_self _).symm
            rw [hw_inner, ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, rfl⟩ h), hpj] at h1
            exact_mod_cast h1
          rw [hw0]; simp
        · simp only [ne_eq, hpj, not_false_eq_true, ↓reduceIte]
          dsimp only [χ]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hpj)]
          have hp_pos : 0 < pQ j := lt_of_le_of_ne (hpQ_nn j) (Ne.symm hpj)
          have hpne : (Real.sqrt (pQ j) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp_pos).ne'
          have hDne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hDpos).ne'
          field_simp [hpne, hDne]
      · simp [hαβ]
    simp_rw [hterm_j]
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, Ψ, purifiedState]
      rw [← Finset.mul_sum, ← hV_expand cQ_x cE_x b, ← hx_merge]
      ring
    · simp [hαβ]
  -- Deduce E_full * PF = ketBra Ψ Ψ from hE_on_basis!
  have hE_PF : E_full * PF = ketBra Ψ Ψ := by
    ext ⟨x, b⟩ ⟨y, f⟩
    -- Column (y, f) of PF is ∑_α star (V y α) • (V_α ⊗ |f⟩)
    have hPF_col : (fun p : Config Λ q × Fin D => PF p (y, f)) =
        ∑ α : Fin D, star (V y α) • (fun p : Config Λ q × Fin D => if p.2 = f then V p.1 α else 0) := by
      funext ⟨x', b'⟩
      simp only [PF, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hIso.range_eq, Matrix.mul_apply]
      by_cases hbf : b' = f
      · subst hbf
        simp only [↓reduceIte, mul_one, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl (fun α _ => mul_comm _ _)
      · simp [hbf]
    have hL : (E_full * PF) (x, b) (y, f) = E_full.mulVec (fun p => PF p (y, f)) (x, b) := rfl
    rw [hL, hPF_col, Matrix.mulVec_sum, Finset.sum_apply]
    have hterm : ∀ α : Fin D,
        E_full.mulVec (star (V y α) • (fun p => if p.2 = f then V p.1 α else 0)) (x, b) =
        if α = f then star (V y f) * ((Real.sqrt (D : ℝ) : ℂ)⁻¹ * Ψ (x, b)) else 0 := by
      intro α
      rw [Matrix.mulVec_smul, hE_on_basis α f]
      by_cases haf : α = f
      · subst haf; simp [smul_eq_mul]
      · simp [haf]
    simp_rw [hterm]
    rw [Finset.sum_eq_single f]
    · simp only [↓reduceIte, ketBra, Matrix.of_apply, Ψ, purifiedState, star_mul', Complex.star_def,
        map_inv₀, Complex.conj_ofReal]
      ring
    · intro α _ hα; simp [hα]
    · intro h; exact absurd (Finset.mem_univ f) h
  have hPF_E : PF * E_full = E_full * PF := by
    have h := congr_arg Matrix.conjTranspose hE_PF
    rw [Matrix.conjTranspose_mul, hPF_proj.1.eq, hE_full_proj.1.eq, (ketBra_isHermitian Ψ).eq] at h
    rw [h, hE_PF]
  have hΨ_unit : vecNormSq Ψ = 1 := by
    unfold vecNormSq Ψ purifiedState
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : ∀ b : Fin D, ∑ x : Config Λ q, ‖((Real.sqrt (D : ℝ) : ℂ)⁻¹) * V x b‖ ^ 2 = (D : ℝ)⁻¹ := by
      intro b
      have hnorm : ∀ x, ‖((Real.sqrt (D : ℝ) : ℂ)⁻¹) * V x b‖ ^ 2 = (D : ℝ)⁻¹ * ‖V x b‖ ^ 2 := by
        intro x
        rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hDpos.le]
      simp_rw [hnorm, ← Finset.mul_sum]
      have hVV := congr_fun (congr_fun hIso.iso b) b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hVV
      have hre := congr_arg Complex.re hVV
      have hsum_eq : (∑ x, star (V x b) * V x b).re = ∑ x, ‖V x b‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun x _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq])
      rw [hsum_eq, Complex.one_re] at hre
      rw [hre, mul_one]
    simp_rw [hcol]
    simp [hDpos.ne']
  have hPF_Ψ : PF.mulVec Ψ = Ψ := by
    have h1 : (E_full * PF).mulVec Ψ = Ψ := by
      rw [hE_PF, ketBra_mulVec, vecInner_self, hΨ_unit]; simp
    have h2 : PF.mulVec ((E_full * PF).mulVec Ψ) = PF.mulVec Ψ := congr_arg PF.mulVec h1
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPF_E, Matrix.mul_assoc, hPF_proj.2] at h2
    -- h2 : (E_full * PF) *ᵥ Ψ = PF *ᵥ Ψ
    rw [h1] at h2
    exact h2.symm
  have hPF_E_PF : PF * E_full * PF = ketBra Ψ Ψ := by
    rw [Matrix.mul_assoc, hE_PF]
    ext p r
    change (PF.mulVec (fun s => Ψ s * star (Ψ r))) p = Ψ p * star (Ψ r)
    have hfn : (fun s => Ψ s * star (Ψ r)) = star (Ψ r) • Ψ := by
      funext s; simp [mul_comm]
    rw [hfn, Matrix.mulVec_smul, hPF_Ψ, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨E, hE_proj, hPF_E.symm, hPF_E_PF, ?_⟩
  -- Finally prove HasUniqueGroundState (H ⊗ 1 + Δ (1 - E_full)) Ψ 0 Δ
  let HI := H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  let G := HI + (Δ : ℂ) • (1 - E_full)
  have hHI_herm : HI.IsHermitian := by
    dsimp [HI]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hBand.h_herm.eq, Matrix.conjTranspose_one]
  have h1mE_proj : IsOrthProj (1 - E_full) := isOrthProj_sub_one hE_full_proj
  have hG_herm : G.IsHermitian := by
    refine hHI_herm.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1mE_proj.1.eq]
  -- H P = 0 (since 0 ≤ P H P ≤ 0 and H P = P H)
  have hHP_zero : H * P = 0 := by
    have hPHP_zero : P * H * P = 0 := by
      have hPHP_h : (P * H * P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hBand.p_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
      have h0 : ((0 : ℝ) : ℂ) • P = 0 := by simp
      have h00 : (((0 + 0 : ℝ) : ℂ)) • P = 0 := by simp
      have hlo := (matrixLe_iff_quad (by rw [h0]; exact Matrix.isHermitian_zero) hPHP_h).mp hBand.band_lo
      have hhi := (matrixLe_iff_quad hPHP_h (by rw [h00]; exact Matrix.isHermitian_zero)).mp hBand.band_hi
      -- For every v, ⟨v, P H P v⟩ = 0, so by eigenvalues of Hermitian P H P, all eigenvalues = 0
      have hquad0 : ∀ v, (vecInner v ((P * H * P).mulVec v)).re = 0 := by
        intro v
        have h1 := hlo v; have h2 := hhi v
        rw [h0, Matrix.zero_mulVec] at h1
        rw [h00, Matrix.zero_mulVec] at h2
        have hzv : (vecInner v 0).re = 0 := by simp [vecInner]
        rw [hzv] at h1 h2
        linarith
      -- Hermitian with all eigenvalues 0 is 0
      have heig0 : ∀ j, hPHP_h.eigenvalues j = 0 := by
        intro j
        have hq := hquad0 (⇑(hPHP_h.eigenvectorBasis j))
        have heig : (P * H * P).mulVec (⇑(hPHP_h.eigenvectorBasis j)) =
            (hPHP_h.eigenvalues j : ℂ) • (⇑(hPHP_h.eigenvectorBasis j)) := hPHP_h.mulVec_eigenvectorBasis j
        have hunit : vecNormSq (⇑(hPHP_h.eigenvectorBasis j)) = 1 := by
          have h := hPHP_h.eigenvectorBasis.inner_eq_ite j j
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h
          have h' : vecInner (⇑(hPHP_h.eigenvectorBasis j)) (⇑(hPHP_h.eigenvectorBasis j)) = 1 := by
            simpa [vecInner, dotProduct, mul_comm] using h
          rw [vecInner_self] at h'
          exact_mod_cast h'
        rw [heig, vecInner_smul_right, vecInner_self, hunit] at hq
        simpa using hq
      have hsp := hPHP_h.spectral_theorem
      have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hPHP_h.eigenvalues) = (0 : Matrix (Config Λ q) (Config Λ q) ℂ) := by
        ext i j; simp [Matrix.diagonal, heig0]
      rw [hdiag0] at hsp
      simpa using hsp
    calc H * P = H * (P * P) := by rw [hBand.p_proj.2]
      _ = (H * P) * P := (Matrix.mul_assoc H P P).symm
      _ = (P * H) * P := by rw [hBand.comm]
      _ = 0 := hPHP_zero
  have hG_eig : G.mulVec Ψ = (0 : ℂ) • Ψ := by
    rw [zero_smul]
    dsimp only [G]
    have hHI_Ψ : HI.mulVec Ψ = 0 := by
      have hHIPF : HI * PF = 0 := by
        dsimp [HI, PF]; rw [← Matrix.mul_kronecker_mul, hHP_zero, Matrix.zero_kronecker]
      rw [← hPF_Ψ, Matrix.mulVec_mulVec, hHIPF, Matrix.zero_mulVec]
    have h1mE_Ψ : (1 - E_full).mulVec Ψ = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hE_Ψ : E_full.mulVec Ψ = Ψ := by
        conv_lhs => rw [← hPF_Ψ]
        rw [Matrix.mulVec_mulVec, hE_PF, ketBra_mulVec, vecInner_self, hΨ_unit]; simp
      rw [hE_Ψ, sub_self]
    rw [Matrix.add_mulVec, hHI_Ψ, zero_add, Matrix.smul_mulVec, h1mE_Ψ, smul_zero]
  refine ⟨hG_herm, hΨ_unit, hG_eig, ?_⟩
  -- Show Δ • (1 - |Ψ⟩⟨Ψ|) ≤ G - 0 • 1 = G
  have hL_h : ((Δ : ℂ) • (1 - ketBra Ψ Ψ)).IsHermitian := by
    have h1 := Matrix.isHermitian_one.sub (ketBra_isHermitian Ψ)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1.eq]
  have hR_h : (G - ((0 : ℝ) : ℂ) • 1).IsHermitian := by simp [hG_herm]
  rw [matrixLe_iff_quad hL_h hR_h]
  intro x
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  let a := PF.mulVec x
  let b := (1 - PF).mulVec x
  have hsplit : x = a + b := by dsimp [a, b]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have ha_in : PF.mulVec a = a := by dsimp [a]; rw [Matrix.mulVec_mulVec, hPF_proj.2]
  have hb_out : PF.mulVec b = 0 := by
    dsimp [b]; rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hPF_proj.2, sub_self, Matrix.zero_mulVec]
  -- (1) HI ≥ Δ (1 - PF)
  have hHI_ge : Δ * vecNormSq b ≤ (vecInner x (HI.mulVec x)).re := by
    have hHIPF : HI * PF = 0 := by
      dsimp [HI, PF]; rw [← Matrix.mul_kronecker_mul, hHP_zero, Matrix.zero_kronecker]
    have hPFHI : PF * HI = 0 := by
      have h := congr_arg Matrix.conjTranspose hHIPF
      rwa [Matrix.conjTranspose_mul, hPF_proj.1.eq, hHI_herm.eq, Matrix.conjTranspose_zero] at h
    have hHI_x : vecInner x (HI.mulVec x) = vecInner b (HI.mulVec b) := by
      have h1 : HI.mulVec a = 0 := by dsimp [a]; rw [Matrix.mulVec_mulVec, hHIPF, Matrix.zero_mulVec]
      have h2 : vecInner a (HI.mulVec b) = 0 := by
        dsimp [a]; rw [vecInner_mulVec_left, hPF_proj.1.eq, Matrix.mulVec_mulVec, hPFHI, Matrix.zero_mulVec]
        simp [vecInner]
      conv_lhs => rw [hsplit]
      rw [Matrix.mulVec_add, h1, zero_add, vecInner_add_left, h2, zero_add]
    rw [hHI_x]
    have hslice : (vecInner b (HI.mulVec b)).re =
        ∑ f : Fin D, (vecInner (fun z => b (z, f)) (H.mulVec (fun z => b (z, f)))).re := by
      have h1 : vecInner b (HI.mulVec b) =
          ∑ f : Fin D, vecInner (fun z => b (z, f)) (H.mulVec (fun z => b (z, f))) := by
        unfold vecInner HI Matrix.mulVec dotProduct
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun z _ => ?_))
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_eq_single f]
        · simp [Matrix.kroneckerMap_apply]
        · intro f' _ hf'; simp [Matrix.kroneckerMap_apply, hf'.symm]
        · intro h'; exact absurd (Finset.mem_univ f) h'
      rw [h1, Complex.re_sum]
    have hnorm_slice : vecNormSq b = ∑ f : Fin D, vecNormSq (fun z => b (z, f)) := by
      unfold vecNormSq; rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hslice, hnorm_slice, Finset.mul_sum]
    refine Finset.sum_le_sum (fun f _ => ?_)
    have hbf_out : (1 - P).mulVec (fun z => b (z, f)) = fun z => b (z, f) := by
      have hPf : P.mulVec (fun z => b (z, f)) = 0 := by
        funext z
        have hz := congr_fun hb_out (z, f)
        dsimp only [PF, Matrix.mulVec, dotProduct] at hz
        rw [Fintype.sum_prod_type] at hz
        have hs : ∀ y, ∑ f' : Fin D, (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) (z, f) (y, f') * b (y, f') =
            P z y * b (y, f) := by
          intro y
          rw [Finset.sum_eq_single f]
          · simp [Matrix.kroneckerMap_apply]
          · intro f' _ hf'; simp [Matrix.kroneckerMap_apply, hf'.symm]
          · intro h'; exact absurd (Finset.mem_univ f) h'
        have hsum : ∑ y, P z y * b (y, f) =
            ∑ y, ∑ f' : Fin D, (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) (z, f) (y, f') * b (y, f') :=
          Finset.sum_congr rfl (fun y _ => (hs y).symm)
        change ∑ y, P z y * b (y, f) = 0
        rw [hsum, hz]; rfl
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPf, sub_zero]
    have hQ_proj := isOrthProj_sub_one hBand.p_proj
    have hR_herm : ((1 - P) * H * (1 - P)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hQ_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
    have hL_herm : (((0 + 0 + Δ : ℝ) : ℂ) • (1 - P)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQ_proj.1.eq]
    have hq := (matrixLe_iff_quad hL_herm hR_herm).mp hBand.gap_bound (fun z => b (z, f))
    rw [vecInner_sandwich (1 - P) H hQ_proj.1, hbf_out, Matrix.smul_mulVec, hbf_out,
        vecInner_smul_right, vecInner_self] at hq
    simpa [zero_add] using hq
  -- (2) (1 - E_full) ≥ PF - |Ψ⟩⟨Ψ|
  have h1mE_ge : (vecNormSq a - ‖vecInner Ψ x‖ ^ 2) ≤ (vecInner x ((1 - E_full).mulVec x)).re := by
    have hcomm : (1 - E_full) * PF = PF * (1 - E_full) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hPF_E]
    have hcross : vecInner a ((1 - E_full).mulVec b) = 0 := by
      rw [← ha_in, vecInner_mulVec_left, hPF_proj.1.eq, Matrix.mulVec_mulVec, ← hcomm,
          ← Matrix.mulVec_mulVec, hb_out, Matrix.mulVec_zero]; simp [vecInner]
    have hcross2 : vecInner b ((1 - E_full).mulVec a) = 0 := by
      have h1 := congr_arg star hcross
      rw [vecInner_conj_symm, vecInner_mulVec_left, h1mE_proj.1.eq, star_zero] at h1
      exact h1
    have hexp : (vecInner x ((1 - E_full).mulVec x)).re =
        (vecInner a ((1 - E_full).mulVec a)).re + (vecInner b ((1 - E_full).mulVec b)).re := by
      conv_lhs => rw [hsplit]
      rw [Matrix.mulVec_add, vecInner_add_left, vecInner_add_right, vecInner_add_right,
          hcross, hcross2, add_zero, zero_add, Complex.add_re]
    have hb_nn : 0 ≤ (vecInner b ((1 - E_full).mulVec b)).re := by
      rw [isOrthProj_quad_eq_normSq h1mE_proj]; exact vecNormSq_nonneg _
    have ha_eq : (vecInner a ((1 - E_full).mulVec a)).re = vecNormSq a - ‖vecInner Ψ x‖ ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, vecInner_self]
      have hEa : vecInner a (E_full.mulVec a) = ((‖vecInner Ψ x‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [a]
        rw [← vecInner_sandwich PF E_full hPF_proj.1, hPF_E_PF, vecInner_ketBra,
            ← vecInner_conj_symm Ψ x, Complex.star_def, mul_comm (starRingEnd ℂ (vecInner Ψ x)),
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hEa, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    linarith
  have hnorm_split : vecNormSq x = vecNormSq a + vecNormSq b := by
    have hab : vecInner a b = 0 := by
      rw [← ha_in, vecInner_mulVec_left, hPF_proj.1.eq, hb_out]; simp [vecInner]
    conv_lhs => rw [hsplit]
    rw [vecNormSq_add, hab]; simp
  have hLHS : (vecInner x (((Δ : ℂ) • (1 - ketBra Ψ Ψ)).mulVec x)).re =
      Δ * (vecNormSq x - ‖vecInner Ψ x‖ ^ 2) := by
    rw [Matrix.smul_mulVec, vecInner_smul_right, Matrix.sub_mulVec, Matrix.one_mulVec,
        vecInner_sub_right, vecInner_self, vecInner_ketBra, ← vecInner_conj_symm Ψ x,
        Complex.star_def, mul_comm (starRingEnd ℂ (vecInner Ψ x)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    norm_cast
  have hRHS : (vecInner x (G.mulVec x)).re =
      (vecInner x (HI.mulVec x)).re + Δ * (vecInner x ((1 - E_full).mulVec x)).re := by
    dsimp only [G]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecInner_add_right, vecInner_smul_right, Complex.add_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hLHS, hRHS, hnorm_split]
  nlinarith

end QuantumStorageAreaLaw
