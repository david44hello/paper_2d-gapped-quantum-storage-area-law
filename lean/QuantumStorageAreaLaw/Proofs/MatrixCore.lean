-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Defs.QuantumSpin

/-!
# Shared finite-dimensional matrix, inner-product, and spectral-gap helpers

Reusable lemmas for `vecInner`, `vecNormSq`, `vecNorm`, `OpNormLe`, `MatrixLe`,
`IsOrthProj`, `ketBra`, `pureTraceDist`, and a Courant--Fischer ground-state / gap
extraction lemma used across `Compression`, `ExactAndApproxPins`, and `Section5Spectral`.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

section VecInner

variable {α : Type*} [Fintype α]

lemma vecNormSq_nonneg (v : α → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma vecNorm_nonneg (v : α → ℂ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq (v : α → ℂ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma vecInner_self (v : α → ℂ) : vecInner v v = (vecNormSq v : ℂ) := by
  unfold vecInner vecNormSq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma vecInner_self_re (v : α → ℂ) : (vecInner v v).re = vecNormSq v := by
  rw [vecInner_self, Complex.ofReal_re]

lemma vecInner_conj_symm (u v : α → ℂ) : star (vecInner u v) = vecInner v u := by
  unfold vecInner
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_comm]

lemma vecInner_add_left (u₁ u₂ v : α → ℂ) :
    vecInner (u₁ + u₂) v = vecInner u₁ v + vecInner u₂ v := by
  unfold vecInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [add_mul]

lemma vecInner_add_right (u v₁ v₂ : α → ℂ) :
    vecInner u (v₁ + v₂) = vecInner u v₁ + vecInner u v₂ := by
  unfold vecInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_add]

lemma vecInner_sub_left (u₁ u₂ v : α → ℂ) :
    vecInner (u₁ - u₂) v = vecInner u₁ v - vecInner u₂ v := by
  unfold vecInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [sub_mul]

lemma vecInner_sub_right (u v₁ v₂ : α → ℂ) :
    vecInner u (v₁ - v₂) = vecInner u v₁ - vecInner u v₂ := by
  unfold vecInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_sub]

lemma vecInner_smul_left (c : ℂ) (u v : α → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  unfold vecInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_assoc]

lemma vecInner_smul_right (c : ℂ) (u v : α → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  unfold vecInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma vecNormSq_smul (c : ℂ) (v : α → ℂ) :
    vecNormSq (c • v) = ‖c‖ ^ 2 * vecNormSq v := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_pow]

lemma vecNormSq_add (u v : α → ℂ) :
    vecNormSq (u + v) = vecNormSq u + vecNormSq v + 2 * (vecInner u v).re := by
  have h : (vecNormSq (u + v) : ℂ) = vecInner (u + v) (u + v) := (vecInner_self _).symm
  rw [vecInner_add_left, vecInner_add_right, vecInner_add_right,
      vecInner_self, vecInner_self, ← vecInner_conj_symm u v] at h
  have hre := congr_arg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
  linarith

lemma vecNormSq_sub (u v : α → ℂ) :
    vecNormSq (u - v) = vecNormSq u + vecNormSq v - 2 * (vecInner u v).re := by
  have h : (vecNormSq (u - v) : ℂ) = vecInner (u - v) (u - v) := (vecInner_self _).symm
  rw [vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
      vecInner_self, vecInner_self, ← vecInner_conj_symm u v] at h
  have hre := congr_arg Complex.re h
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at hre
  linarith

lemma vecInner_eq_dotProduct (u v : α → ℂ) : vecInner u v = star u ⬝ᵥ v := rfl

lemma vecInner_mulVec_left (A : Matrix α α ℂ) (u v : α → ℂ) :
    vecInner (A.mulVec u) v = vecInner u (Aᴴ.mulVec v) := by
  simp only [vecInner_eq_dotProduct, star_mulVec, dotProduct_mulVec]

lemma vecInner_hermitian_im {A : Matrix α α ℂ} (hA : A.IsHermitian) (v : α → ℂ) :
    (vecInner v (A.mulVec v)).im = 0 := by
  have h : star (vecInner v (A.mulVec v)) = vecInner v (A.mulVec v) := by
    rw [vecInner_conj_symm, vecInner_mulVec_left, hA.eq]
  rw [Complex.star_def] at h
  have him := congr_arg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

lemma vecInner_cauchy_schwarz_sq (u v : α → ℂ) :
    ‖vecInner u v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  let eu : EuclideanSpace ℂ α := WithLp.toLp 2 u
  let ev : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hcs : ‖inner ℂ eu ev‖ ≤ ‖eu‖ * ‖ev‖ := norm_inner_le_norm eu ev
  have hin : inner ℂ eu ev = vecInner u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [vecInner, dotProduct, mul_comm, eu, ev]
  have hnu : ‖eu‖ ^ 2 = vecNormSq u := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hnv : ‖ev‖ ^ 2 = vecNormSq v := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [hin] at hcs
  have hsq : ‖vecInner u v‖ ^ 2 ≤ (‖eu‖ * ‖ev‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [mul_pow, hnu, hnv] at hsq
  exact hsq

lemma vecInner_cauchy_schwarz (u v : α → ℂ) :
    ‖vecInner u v‖ ≤ vecNorm u * vecNorm v := by
  have h := vecInner_cauchy_schwarz_sq u v
  have h1 : ‖vecInner u v‖ ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]; exact h
  exact le_of_sq_le_sq h1 (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

lemma vecNorm_add_le (u v : α → ℂ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecNormSq (u + v) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNormSq_add]
    have hre : (vecInner u v).re ≤ ‖vecInner u v‖ := Complex.re_le_norm _
    have hcs := vecInner_cauchy_schwarz u v
    have hu := vecNorm_sq u
    have hv := vecNorm_sq v
    nlinarith
  have h1 : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rwa [vecNorm_sq]
  exact le_of_sq_le_sq h1 (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

lemma vecNormSq_eq_zero_iff (v : α → ℂ) : vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : ‖v i‖ ^ 2 = 0 := by
      have hle : ‖v i‖ ^ 2 ≤ vecNormSq v :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
      have hge := sq_nonneg ‖v i‖
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl; simp [vecNormSq]

lemma opNormLe_quad {A : Matrix α α ℂ} {C : ℝ} (hA : OpNormLe A C) (u v : α → ℂ) :
    ‖vecInner u (A.mulVec v)‖ ≤ C * vecNorm u * vecNorm v := by
  have hcs := vecInner_cauchy_schwarz u (A.mulVec v)
  have hAv : vecNorm (A.mulVec v) ≤ C * vecNorm v := by
    have h1 : vecNorm (A.mulVec v) ^ 2 ≤ (C * vecNorm v) ^ 2 := by
      rw [vecNorm_sq, mul_pow, vecNorm_sq]
      exact hA.2 v
    exact le_of_sq_le_sq h1 (mul_nonneg hA.1 (vecNorm_nonneg v))
  calc ‖vecInner u (A.mulVec v)‖
      ≤ vecNorm u * vecNorm (A.mulVec v) := hcs
    _ ≤ vecNorm u * (C * vecNorm v) := mul_le_mul_of_nonneg_left hAv (vecNorm_nonneg u)
    _ = C * vecNorm u * vecNorm v := by ring

lemma ketBra_mulVec (u v x : α → ℂ) : (ketBra u v).mulVec x = vecInner v x • u := by
  funext i
  simp only [ketBra, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    vecInner, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

omit [Fintype α] in
lemma ketBra_isHermitian (u : α → ℂ) : (ketBra u u).IsHermitian := by
  ext i j
  simp [ketBra, Matrix.conjTranspose_apply, mul_comm]

lemma vecInner_ketBra (u v x y : α → ℂ) :
    vecInner x ((ketBra u v).mulVec y) = vecInner x u * vecInner v y := by
  rw [ketBra_mulVec, vecInner_smul_right, mul_comm]

lemma matrixLe_iff_quad {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    MatrixLe A B ↔ ∀ v : α → ℂ, (vecInner v (A.mulVec v)).re ≤ (vecInner v (B.mulVec v)).re := by
  unfold MatrixLe
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩ v
    have h := hquad v
    have hre : 0 ≤ (star v ⬝ᵥ (B - A).mulVec v).re := (Complex.le_def.mp h).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
    simpa [vecInner_eq_dotProduct] using sub_nonneg.mp hre
  · intro hquad
    refine ⟨hB.sub hA, fun v => ?_⟩
    rw [Complex.le_def]
    have him := vecInner_hermitian_im (hB.sub hA) v
    have hre : 0 ≤ (vecInner v ((B - A).mulVec v)).re := by
      rw [Matrix.sub_mulVec, vecInner_sub_right, Complex.sub_re]
      exact sub_nonneg.mpr (hquad v)
    simpa [vecInner_eq_dotProduct] using And.intro hre him.symm

lemma posSemidef_quad_nonneg {A : Matrix α α ℂ} (hA : A.PosSemidef) (v : α → ℂ) :
    0 ≤ (vecInner v (A.mulVec v)).re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
  exact (Complex.le_def.mp h).1

lemma isOrthProj_mulVec_normSq_le [DecidableEq α] {P : Matrix α α ℂ} (hP : IsOrthProj P)
    (v : α → ℂ) : vecNormSq (P.mulVec v) ≤ vecNormSq v := by
  have h1 : vecInner (P.mulVec v) (v - P.mulVec v) = 0 := by
    rw [vecInner_mulVec_left, hP.1.eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.2, sub_self]
    simp [vecInner]
  have hsplit : v = P.mulVec v + (v - P.mulVec v) := by abel
  have hnorm : vecNormSq v = vecNormSq (P.mulVec v) + vecNormSq (v - P.mulVec v) := by
    conv_lhs => rw [hsplit]
    rw [vecNormSq_add, h1]
    simp
  have hnn := vecNormSq_nonneg (v - P.mulVec v)
  linarith

lemma isOrthProj_quad_eq_normSq [DecidableEq α] {P : Matrix α α ℂ} (hP : IsOrthProj P)
    (v : α → ℂ) : (vecInner v (P.mulVec v)).re = vecNormSq (P.mulVec v) := by
  have h : vecInner v (P.mulVec v) = vecInner (P.mulVec v) (P.mulVec v) := by
    rw [vecInner_mulVec_left, hP.1.eq, Matrix.mulVec_mulVec, hP.2]
  rw [h, vecInner_self_re]

lemma isOrthProj_sub_one [DecidableEq α] {P : Matrix α α ℂ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) := by
  refine ⟨Matrix.isHermitian_one.sub hP.1, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP.2]
  abel

lemma vecInner_sandwich [DecidableEq α] (A B : Matrix α α ℂ) (hA : A.IsHermitian) (u v : α → ℂ) :
    vecInner u ((A * B * A).mulVec v) = vecInner (A.mulVec u) (B.mulVec (A.mulVec v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecInner_mulVec_left, hA.eq]

lemma hasUniqueGroundState_quad_ge [DecidableEq α] {H : Matrix α α ℂ} {ω : α → ℂ} {E₀ Δ : ℝ}
    (hGS : HasUniqueGroundState H ω E₀ Δ) (hΔ : 0 ≤ Δ) (x : α → ℂ) :
    E₀ * vecNormSq x ≤ (vecInner x (H.mulVec x)).re := by
  have hL_h : ((Δ : ℂ) • (1 - ketBra ω ω)).IsHermitian := by
    have h1 := Matrix.isHermitian_one.sub (ketBra_isHermitian ω)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1.eq]
  have hR_h : (H - (E₀ : ℂ) • 1).IsHermitian := by
    have h1 : ((E₀ : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    exact hGS.h_herm.sub h1
  have hq := (matrixLe_iff_quad hL_h hR_h).mp hGS.gap x
  have hL_eval : (vecInner x (((Δ : ℂ) • (1 - ketBra ω ω)).mulVec x)).re =
      Δ * (vecNormSq x - ‖vecInner ω x‖ ^ 2) := by
    rw [Matrix.smul_mulVec, vecInner_smul_right, Matrix.sub_mulVec, Matrix.one_mulVec,
        vecInner_sub_right, vecInner_self, vecInner_ketBra, ← vecInner_conj_symm ω x,
        Complex.star_def, mul_comm (starRingEnd ℂ (vecInner ω x)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    norm_cast
  have hR_eval : (vecInner x ((H - (E₀ : ℂ) • 1).mulVec x)).re =
      (vecInner x (H.mulVec x)).re - E₀ * vecNormSq x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_sub_right,
        vecInner_smul_right, vecInner_self, Complex.sub_re]
    simp
  rw [hL_eval, hR_eval] at hq
  have hcs := vecInner_cauchy_schwarz_sq ω x
  rw [hGS.unit, one_mul] at hcs
  have hnn : 0 ≤ Δ * (vecNormSq x - ‖vecInner ω x‖ ^ 2) := mul_nonneg hΔ (sub_nonneg.mpr hcs)
  linarith

lemma hasUniqueGroundState_quad_orth [DecidableEq α] {H : Matrix α α ℂ} {ω : α → ℂ} {E₀ Δ : ℝ}
    (hGS : HasUniqueGroundState H ω E₀ Δ) (x : α → ℂ) (horth : vecInner ω x = 0) :
    (E₀ + Δ) * vecNormSq x ≤ (vecInner x (H.mulVec x)).re := by
  have hL_h : ((Δ : ℂ) • (1 - ketBra ω ω)).IsHermitian := by
    have h1 := Matrix.isHermitian_one.sub (ketBra_isHermitian ω)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1.eq]
  have hR_h : (H - (E₀ : ℂ) • 1).IsHermitian := by
    have h1 : ((E₀ : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    exact hGS.h_herm.sub h1
  have hq := (matrixLe_iff_quad hL_h hR_h).mp hGS.gap x
  rw [Matrix.smul_mulVec, vecInner_smul_right, Matrix.sub_mulVec, Matrix.one_mulVec,
      vecInner_sub_right, vecInner_self, vecInner_ketBra, horth, mul_zero, sub_zero] at hq
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_sub_right,
      vecInner_smul_right, vecInner_self, Complex.sub_re] at hq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq
  linarith

lemma pureTraceDist_eq_perp (u v : α → ℂ) (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    pureTraceDist u v = vecNorm (v - vecInner u v • u) := by
  unfold pureTraceDist vecNorm
  congr 1
  rw [vecNormSq_sub, vecNormSq_smul, hu, hv, mul_one, vecInner_smul_right]
  have hmul : (vecInner u v * vecInner v u).re = ‖vecInner u v‖ ^ 2 := by
    rw [← vecInner_conj_symm u v, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  linarith

/-- Courant--Fischer ground-state and spectral-gap extraction on a finite-dimensional
Hermitian matrix `G`: if a unit vector `ψ` has energy `⟨ψ, G ψ⟩ ≤ μ` and every vector
orthogonal to `ψ` has Rayleigh quotient `≥ β` (with `μ < β`), then `G` has a unique
ground state `u` with eigenvalue `lam0 ≤ μ`, gap `≥ β - lam0`, and residual bound
`(β - lam0) * pureTraceDist u ψ ≤ vecNorm (G.mulVec ψ - (lam0 : ℂ) • ψ)`. -/
theorem hermitian_ground_state_of_gap [DecidableEq α]
    {G : Matrix α α ℂ} (hG : G.IsHermitian)
    (ψ : α → ℂ) (hψ : vecNormSq ψ = 1)
    (μ β : ℝ) (hμ : (vecInner ψ (G.mulVec ψ)).re ≤ μ)
    (hβ : ∀ x : α → ℂ, vecInner ψ x = 0 → β * vecNormSq x ≤ (vecInner x (G.mulVec x)).re)
    (hμβ : μ < β) :
    ∃ (u : α → ℂ) (lam0 : ℝ),
      HasUniqueGroundState G u lam0 (β - lam0) ∧
      lam0 ≤ μ ∧
      (β - lam0) * pureTraceDist u ψ ≤ vecNorm (G.mulVec ψ - (lam0 : ℂ) • ψ) ∧
      (β - lam0) * (1 - ‖vecInner u ψ‖ ^ 2) ≤ (vecInner ψ (G.mulVec ψ)).re - lam0 := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [vecNormSq] at hψ
  -- Pick index i₀ minimizing hG.eigenvalues
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ hG.eigenvalues Finset.univ_nonempty
  let lam0 : ℝ := hG.eigenvalues i₀
  let e : α → (α → ℂ) := fun j => ⇑(hG.eigenvectorBasis j)
  have he_eig : ∀ j, G.mulVec (e j) = (hG.eigenvalues j : ℂ) • e j := fun j =>
    hG.mulVec_eigenvectorBasis j
  have he_ortho : ∀ j k, vecInner (e j) (e k) = if j = k then 1 else 0 := by
    intro j k
    have h := hG.eigenvectorBasis.inner_eq_ite j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [vecInner, dotProduct, mul_comm, e] using h
  have he_unit : ∀ j, vecNormSq (e j) = 1 := by
    intro j
    have h := he_ortho j j
    simp only [↓reduceIte, vecInner_self] at h
    exact_mod_cast h
  -- Expansion of any vector x in the eigenbasis e
  have h_expand : ∀ x : α → ℂ, x = ∑ j : α, vecInner (e j) x • e j := by
    intro x
    let ex : EuclideanSpace ℂ α := WithLp.toLp 2 x
    have hsum := hG.eigenvectorBasis.sum_repr' ex
    funext a
    have ha := congr_arg (fun y : EuclideanSpace ℂ α => y.ofLp a) hsum
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show x a = ex.ofLp a from rfl, ← ha]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hin : inner ℂ (hG.eigenvectorBasis j) ex = vecInner (e j) x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [vecInner, dotProduct, mul_comm, e, ex]
    rw [hin]
  have h_parseval : ∀ x : α → ℂ, vecNormSq x = ∑ j : α, ‖vecInner (e j) x‖ ^ 2 := by
    intro x
    have hx := h_expand x
    have h1 : (vecNormSq x : ℂ) = vecInner x x := (vecInner_self x).symm
    conv_rhs at h1 => rw [hx]
    have h2 : vecInner (∑ j, vecInner (e j) x • e j) (∑ k, vecInner (e k) x • e k) =
        ∑ j : α, ((‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by
      have hlin_r : ∀ (u : α → ℂ) (f : α → α → ℂ),
          vecInner u (∑ k, f k) = ∑ k, vecInner u (f k) := by
        intro u f; unfold vecInner
        simp_rw [Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      have hlin_l : ∀ (f : α → α → ℂ) (v : α → ℂ),
          vecInner (∑ j, f j) v = ∑ j, vecInner (f j) v := by
        intro f v; unfold vecInner
        simp_rw [Finset.sum_apply, star_sum, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hlin_l]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hlin_r]
      have hterm : ∀ k, vecInner (vecInner (e j) x • e j) (vecInner (e k) x • e k) =
          if j = k then ((‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k
        rw [vecInner_smul_left, vecInner_smul_right, he_ortho j k]
        split_ifs with hjk
        · subst hjk
          rw [mul_one, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp
      simp_rw [hterm]
      simp
    rw [h2] at h1
    have hre := congr_arg Complex.re h1
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    exact hre
  have h_quad : ∀ x : α → ℂ,
      (vecInner x (G.mulVec x)).re = ∑ j : α, hG.eigenvalues j * ‖vecInner (e j) x‖ ^ 2 := by
    intro x
    have hx := h_expand x
    have hGx : G.mulVec x = ∑ j : α, ((hG.eigenvalues j : ℂ) * vecInner (e j) x) • e j := by
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.mulVec_smul, he_eig j, smul_smul, mul_comm]
    have hlin_r : ∀ (u : α → ℂ) (f : α → α → ℂ),
        vecInner u (∑ k, f k) = ∑ k, vecInner u (f k) := by
      intro u f; unfold vecInner
      simp_rw [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hlin_l : ∀ (f : α → α → ℂ) (v : α → ℂ),
        vecInner (∑ j, f j) v = ∑ j, vecInner (f j) v := by
      intro f v; unfold vecInner
      simp_rw [Finset.sum_apply, star_sum, Finset.sum_mul]
      exact Finset.sum_comm
    have hcalc : vecInner x (G.mulVec x) =
        ∑ j : α, ((hG.eigenvalues j * ‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hGx]
      conv_lhs => arg 1; rw [hx]
      rw [hlin_l]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hlin_r]
      have hterm : ∀ k, vecInner (vecInner (e j) x • e j)
          (((hG.eigenvalues k : ℂ) * vecInner (e k) x) • e k) =
          if j = k then ((hG.eigenvalues j * ‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k
        rw [vecInner_smul_left, vecInner_smul_right, he_ortho j k]
        split_ifs with hjk
        · subst hjk
          rw [mul_one, Complex.star_def]
          have hnc : vecInner (e j) x * (starRingEnd ℂ) (vecInner (e j) x) =
              ((‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (starRingEnd ℂ) (vecInner (e j) x) * ((hG.eigenvalues j : ℂ) * vecInner (e j) x)
              = (hG.eigenvalues j : ℂ) * (vecInner (e j) x * (starRingEnd ℂ) (vecInner (e j) x)) := by ring
            _ = (hG.eigenvalues j : ℂ) * ((‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by rw [hnc]
            _ = ((hG.eigenvalues j * ‖vecInner (e j) x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        · simp
      simp_rw [hterm]
      simp
    rw [hcalc, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [Complex.ofReal_re])
  -- lam0 <= μ
  have hlam0_le : lam0 ≤ μ := by
    have h1 : lam0 * vecNormSq ψ ≤ (vecInner ψ (G.mulVec ψ)).re := by
      rw [h_quad ψ, h_parseval ψ, Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hi₀_min j (Finset.mem_univ j)) (sq_nonneg _))
    rw [hψ, mul_one] at h1
    linarith
  -- Courant-Fischer: every j ≠ i₀ has eigenvalues j ≥ β
  have h_other_ge : ∀ j : α, j ≠ i₀ → β ≤ hG.eigenvalues j := by
    intro j hj
    let c₁ : ℂ := vecInner ψ (e j)
    let c₂ : ℂ := -vecInner ψ (e i₀)
    by_cases hc : c₁ = 0 ∧ c₂ = 0
    · -- Then vecInner ψ (e j) = 0 directly
      have h0 : vecInner ψ (e j) = 0 := hc.1
      have hge := hβ (e j) h0
      rw [he_eig j, vecInner_smul_right, vecInner_self, he_unit j, mul_one] at hge
      simpa using hge
    · let x : α → ℂ := c₁ • e i₀ + c₂ • e j
      have hx_orth : vecInner ψ x = 0 := by
        dsimp [x, c₁, c₂]
        rw [vecInner_add_right, vecInner_smul_right, vecInner_smul_right]
        ring
      have h_norm_x : vecNormSq x = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
        dsimp [x]
        rw [vecNormSq_add, vecNormSq_smul, vecNormSq_smul, he_unit i₀, he_unit j, mul_one, mul_one,
            vecInner_smul_left, vecInner_smul_right, he_ortho i₀ j,
            ite_eq_right_iff.mpr (fun h => absurd h hj.symm)]
        simp
      have hx_pos : 0 < vecNormSq x := by
        rw [h_norm_x]
        by_contra hle
        push Not at hle
        have h1 : ‖c₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖]
        have h2 : ‖c₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖]
        exact hc ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
      have hx_quad : (vecInner x (G.mulVec x)).re =
          lam0 * ‖c₁‖ ^ 2 + hG.eigenvalues j * ‖c₂‖ ^ 2 := by
        dsimp [x]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he_eig i₀, he_eig j]
        rw [vecInner_add_left, vecInner_add_right, vecInner_add_right]
        have ho1 : vecInner (e i₀) (e i₀) = 1 := by simp [he_ortho]
        have ho2 : vecInner (e j) (e j) = 1 := by simp [he_ortho]
        have ho3 : vecInner (e i₀) (e j) = 0 := by rw [he_ortho]; exact ite_eq_right_iff.mpr (fun h => absurd h hj.symm)
        have ho4 : vecInner (e j) (e i₀) = 0 := by rw [he_ortho]; exact ite_eq_right_iff.mpr (fun h => absurd h hj)
        simp only [vecInner_smul_left, vecInner_smul_right, ho1, ho2, ho3, ho4,
          mul_zero, mul_one, add_zero, zero_add]
        have hnc1 : (c₁ * ((lam0 : ℂ) * star c₁)).re = lam0 * ‖c₁‖ ^ 2 := by
          have : c₁ * ((lam0 : ℂ) * star c₁) = (lam0 : ℂ) * (c₁ * star c₁) := by ring
          rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        have hnc2 : (c₂ * ((hG.eigenvalues j : ℂ) * star c₂)).re = hG.eigenvalues j * ‖c₂‖ ^ 2 := by
          have : c₂ * ((hG.eigenvalues j : ℂ) * star c₂) = (hG.eigenvalues j : ℂ) * (c₂ * star c₂) := by ring
          rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        rw [Complex.add_re]
        dsimp only [lam0] at hnc1 ⊢
        rw [hnc1, hnc2]
      have hge := hβ x hx_orth
      rw [hx_quad, h_norm_x] at hge
      have hle_j : lam0 ≤ hG.eigenvalues j := hi₀_min j (Finset.mem_univ j)
      have hup : lam0 * ‖c₁‖ ^ 2 + hG.eigenvalues j * ‖c₂‖ ^ 2 ≤
          hG.eigenvalues j * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
        nlinarith [sq_nonneg ‖c₁‖]
      nlinarith
  -- Construct u = e i₀
  refine ⟨e i₀, lam0, ?_, hlam0_le, ?_, ?_⟩
  · -- HasUniqueGroundState G (e i₀) lam0 (β - lam0)
    refine ⟨hG, he_unit i₀, he_eig i₀, ?_⟩
    have hL_herm : (((β - lam0 : ℝ) : ℂ) • (1 - ketBra (e i₀) (e i₀))).IsHermitian := by
      have h1 : (1 - ketBra (e i₀) (e i₀)).IsHermitian :=
        Matrix.isHermitian_one.sub (ketBra_isHermitian (e i₀))
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h1.eq]
    have hR_herm : (G - (lam0 : ℂ) • 1).IsHermitian := by
      have h1 : ((lam0 : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      exact hG.sub h1
    rw [matrixLe_iff_quad hL_herm hR_herm]
    intro x
    have hL_eval : (vecInner x ((((β - lam0 : ℝ) : ℂ) • (1 - ketBra (e i₀) (e i₀))).mulVec x)).re =
        (β - lam0) * (vecNormSq x - ‖vecInner (e i₀) x‖ ^ 2) := by
      rw [Matrix.smul_mulVec, vecInner_smul_right, Matrix.sub_mulVec, Matrix.one_mulVec,
          vecInner_sub_right, vecInner_self, vecInner_ketBra, ← vecInner_conj_symm (e i₀) x,
          Complex.star_def, mul_comm (starRingEnd ℂ (vecInner (e i₀) x)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      norm_cast
    have hR_eval : (vecInner x ((G - (lam0 : ℂ) • 1).mulVec x)).re =
        (vecInner x (G.mulVec x)).re - lam0 * vecNormSq x := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_sub_right,
          vecInner_smul_right, vecInner_self, Complex.sub_re]
      simp
    rw [hL_eval, hR_eval, h_quad x, h_parseval x, Finset.mul_sum]
    have hdiff : ∑ j : α, hG.eigenvalues j * ‖vecInner (e j) x‖ ^ 2 -
        ∑ j : α, lam0 * ‖vecInner (e j) x‖ ^ 2 =
        ∑ j : α, (hG.eigenvalues j - lam0) * ‖vecInner (e j) x‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hdiff]
    have hLsum : (β - lam0) * (∑ j : α, ‖vecInner (e j) x‖ ^ 2 - ‖vecInner (e i₀) x‖ ^ 2) =
        ∑ j ∈ Finset.univ.erase i₀, (β - lam0) * ‖vecInner (e j) x‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i₀)]
    have hRsum : ∑ j : α, (hG.eigenvalues j - lam0) * ‖vecInner (e j) x‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase i₀, (hG.eigenvalues j - lam0) * ‖vecInner (e j) x‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp [lam0]
    rw [hLsum, hRsum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    exact mul_le_mul_of_nonneg_right (by linarith [h_other_ge j hj_ne]) (sq_nonneg _)
  · -- Residual bound: (β - lam0) * pureTraceDist (e i₀) ψ ≤ vecNorm (G ψ - lam0 ψ)
    have hgap_pos : 0 ≤ β - lam0 := by linarith
    have hres_sq : (β - lam0) ^ 2 * (1 - ‖vecInner (e i₀) ψ‖ ^ 2) ≤
        vecNormSq (G.mulVec ψ - (lam0 : ℂ) • ψ) := by
      have hP_psi := h_parseval ψ
      rw [hψ] at hP_psi
      have h_res_parseval := h_parseval (G.mulVec ψ - (lam0 : ℂ) • ψ)
      have h_coord : ∀ j, vecInner (e j) (G.mulVec ψ - (lam0 : ℂ) • ψ) =
          ((hG.eigenvalues j - lam0 : ℝ) : ℂ) * vecInner (e j) ψ := by
        intro j
        have hGej : vecInner (e j) (G.mulVec ψ) = (hG.eigenvalues j : ℂ) * vecInner (e j) ψ := by
          conv_lhs => rw [← hG.eq]
          rw [← vecInner_mulVec_left, he_eig j, vecInner_smul_left,
              Complex.star_def, Complex.conj_ofReal]
        rw [vecInner_sub_right, vecInner_smul_right, hGej]
        push_cast; ring
      rw [h_res_parseval]
      have hterm_norm : ∀ j, ‖vecInner (e j) (G.mulVec ψ - (lam0 : ℂ) • ψ)‖ ^ 2 =
          (hG.eigenvalues j - lam0) ^ 2 * ‖vecInner (e j) ψ‖ ^ 2 := by
        intro j
        rw [h_coord j, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm_norm]
      have h_lhs : (β - lam0) ^ 2 * (1 - ‖vecInner (e i₀) ψ‖ ^ 2) =
          ∑ j ∈ Finset.univ.erase i₀, (β - lam0) ^ 2 * ‖vecInner (e j) ψ‖ ^ 2 := by
        rw [hP_psi, ← Finset.sum_erase_eq_sub (Finset.mem_univ i₀), Finset.mul_sum]
      have h_rhs : ∑ j : α, (hG.eigenvalues j - lam0) ^ 2 * ‖vecInner (e j) ψ‖ ^ 2 =
          ∑ j ∈ Finset.univ.erase i₀, (hG.eigenvalues j - lam0) ^ 2 * ‖vecInner (e j) ψ‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp [lam0]
      rw [h_lhs, h_rhs]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hle : β - lam0 ≤ hG.eigenvalues j - lam0 := by linarith [h_other_ge j hj_ne]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgap_pos hle 2) (sq_nonneg _)
    have hnn1 : 0 ≤ 1 - ‖vecInner (e i₀) ψ‖ ^ 2 := by
      have hcs := vecInner_cauchy_schwarz_sq (e i₀) ψ
      rw [he_unit i₀, hψ, mul_one] at hcs
      linarith
    have hsq : ((β - lam0) * pureTraceDist (e i₀) ψ) ^ 2 ≤
        vecNorm (G.mulVec ψ - (lam0 : ℂ) • ψ) ^ 2 := by
      unfold pureTraceDist
      rw [mul_pow, Real.sq_sqrt hnn1, vecNorm_sq]
      exact hres_sq
    exact le_of_sq_le_sq hsq (vecNorm_nonneg _)
  · -- Energy-overlap bound: (β - lam0) * (1 - ‖⟨e i₀, ψ⟩‖^2) ≤ ⟨ψ, G ψ⟩ - lam0
    have hP_psi := h_parseval ψ
    rw [hψ] at hP_psi
    rw [h_quad ψ]
    have h_lhs : (β - lam0) * (1 - ‖vecInner (e i₀) ψ‖ ^ 2) =
        ∑ j ∈ Finset.univ.erase i₀, (β - lam0) * ‖vecInner (e j) ψ‖ ^ 2 := by
      rw [hP_psi, ← Finset.sum_erase_eq_sub (Finset.mem_univ i₀), Finset.mul_sum]
    have h_rhs : ∑ j : α, hG.eigenvalues j * ‖vecInner (e j) ψ‖ ^ 2 - lam0 =
        ∑ j ∈ Finset.univ.erase i₀, (hG.eigenvalues j - lam0) * ‖vecInner (e j) ψ‖ ^ 2 := by
      have h1 : lam0 = ∑ j : α, lam0 * ‖vecInner (e j) ψ‖ ^ 2 := by
        rw [← Finset.mul_sum, ← hP_psi, mul_one]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      have : ∀ j, hG.eigenvalues j * ‖vecInner (e j) ψ‖ ^ 2 - lam0 * ‖vecInner (e j) ψ‖ ^ 2 =
          (hG.eigenvalues j - lam0) * ‖vecInner (e j) ψ‖ ^ 2 := fun j => by ring
      simp_rw [this]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp [lam0]
    rw [h_lhs, h_rhs]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    exact mul_le_mul_of_nonneg_right (by linarith [h_other_ge j hj_ne]) (sq_nonneg _)

end VecInner

end QuantumStorageAreaLaw
