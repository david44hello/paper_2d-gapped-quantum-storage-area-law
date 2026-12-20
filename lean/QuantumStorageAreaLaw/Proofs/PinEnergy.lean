-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.MatrixCore
import QuantumStorageAreaLaw.Proofs.Operators
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Rayleigh estimates for a band perturbed by a projection. -/

public section
namespace QuantumStorageAreaLaw.PinEnergy

open Matrix
open scoped ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α]
  {m : ℕ} {H P E : Matrix α α ℂ} {w Δ θ t : ℝ}

omit [DecidableEq α] in
theorem penalized (H E : Matrix α α ℂ) (t : ℝ) (x : α → ℂ) :
    (vecInner x ((H - (t : ℂ) • E) *ᵥ x)).re =
      (vecInner x (H *ᵥ x)).re - t * (vecInner x (E *ᵥ x)).re := by
  rw [sub_mulVec, smul_mulVec, vecInner_sub_right, vecInner_smul_right]
  simp

private theorem compression (h : HasGappedBand H P 0 w Δ m) :
    (P * H * P).PosSemidef ∧ MatrixLe (P * H * P) ((w : ℂ) • P) := by
  have hl := h.band_lo
  have hu := h.band_hi
  simp only [MatrixLe, Complex.ofReal_zero, zero_smul, sub_zero, zero_add] at hl hu
  exact ⟨hl, hu⟩

theorem in_band (h : HasGappedBand H P 0 w Δ m) {x : α → ℂ} (hx : P *ᵥ x = x) :
    0 ≤ (vecInner x (H *ᵥ x)).re ∧ (vecInner x (H *ᵥ x)).re ≤ w * vecNormSq x := by
  obtain ⟨hl, hu⟩ := compression h
  have ha := posSemidef_quad_nonneg hl x
  have hb := posSemidef_quad_nonneg hu x
  rw [vecInner_sandwich _ _ h.p_proj.1, hx] at ha
  rw [sub_mulVec, smul_mulVec, vecInner_sub_right, vecInner_sandwich _ _ h.p_proj.1,
    hx, vecInner_smul_right, vecInner_self] at hb
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hb
  exact ⟨ha, sub_nonneg.mp hb⟩

theorem off_band (h : HasGappedBand H P 0 w Δ m) {x : α → ℂ} (hx : P *ᵥ x = 0) :
    (w + Δ) * vecNormSq x ≤ (vecInner x (H *ᵥ x)).re := by
  have ha := posSemidef_quad_nonneg h.gap_bound x
  rw [sub_mulVec, smul_mulVec, vecInner_sub_right, vecInner_sandwich _ _ (isOrthProj_sub_one h.p_proj).1,
    sub_mulVec, one_mulVec, hx, sub_zero, vecInner_smul_right, vecInner_self] at ha
  simpa [sub_nonneg] using ha

theorem norm_in_band (h : HasGappedBand H P 0 w Δ m) (hw : 0 ≤ w)
    {x : α → ℂ} (hx : P *ᵥ x = x) (hu : vecNormSq x = 1) :
    vecNorm (H *ᵥ x) ≤ w := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
    have he : OpNormLe (P * H * P) w := by
      obtain ⟨hl, hb⟩ := compression h
      have hp : 0 ≤ 1 - P := by
        have hi := isOrthProj_sub_one h.p_proj
        have hh := posSemidef_conjTranspose_mul_self (1 - P)
        rw [hi.1.eq, hi.2] at hh
        exact hh.nonneg
      rw [opNormLe_iff, l2_opNorm_toEuclideanCLM,
        CStarAlgebra.norm_le_iff_le_algebraMap _ hw hl.nonneg,
        IsScalarTower.algebraMap_apply ℝ ℂ (Matrix α α ℂ), Algebra.algebraMap_eq_smul_one]
      apply le_trans (b := (w : ℂ) • P) (show P * H * P ≤ _ from hb)
      change (w : ℂ) • P ≤ (w : ℂ) • (1 : Matrix α α ℂ)
      rw [Complex.coe_smul, Complex.coe_smul]
      exact smul_le_smul_of_nonneg_left (sub_nonneg.mp hp) hw
    have hh := he.2 x
    rw [← mulVec_mulVec, hx, ← h.comm, ← mulVec_mulVec, hx, hu, mul_one] at hh
    exact Real.sqrt_le_iff.mpr ⟨hw, hh⟩

theorem penalty_bounds (he : IsOrthProj E) (x : α → ℂ) :
    0 ≤ (vecInner x (E *ᵥ x)).re ∧ (vecInner x (E *ᵥ x)).re ≤ vecNormSq x := by
  rw [isOrthProj_quad_eq_normSq he]
  exact ⟨vecNormSq_nonneg _, isOrthProj_mulVec_normSq_le he _⟩

theorem split_lower (h : HasGappedBand H P 0 w Δ m) (x : α → ℂ) :
    (w+Δ)*vecNormSq (x - P *ᵥ x) ≤ (vecInner x (H *ᵥ x)).re := by
  let a := P *ᵥ x
  let b := x - a
  have ha : P *ᵥ a = a := by unfold a; rw [mulVec_mulVec, h.p_proj.2]
  have hb : P *ᵥ b = 0 := by unfold b; rw [mulVec_sub, ha]; exact sub_self _
  have ho : vecInner a (H *ᵥ b) = 0 := by
    rw [← ha, vecInner_mulVec_left, h.p_proj.1.eq, mulVec_mulVec, ← h.comm, ← mulVec_mulVec, hb]
    simp [vecInner]
  have ho' : vecInner b (H *ᵥ a) = 0 := by
    rw [← ha, mulVec_mulVec, h.comm, ← mulVec_mulVec, ← h.p_proj.1.eq, ← vecInner_mulVec_left, hb]
    simp [vecInner]
  have hx : x = a + b := by unfold b; abel
  conv_rhs => rw [hx, mulVec_add, vecInner_add_left, vecInner_add_right, vecInner_add_right, ho, ho']
  simp only [add_zero, zero_add, Complex.add_re]
  exact (off_band h hb).trans (le_add_of_nonneg_left (in_band h ha).1)

theorem orthogonal_penalty (h : HasGappedBand H P 0 w Δ m) (he : IsOrthProj E)
    {v : α → ℂ} (hp : P *ᵥ v = v) (hθ : 0 ≤ θ)
    (hc : OpNormLe (P * E * P - ketBra v v) θ) (x : α → ℂ) (hx : vecInner v x = 0) :
    (vecInner x (E *ᵥ x)).re ≤ 2 * θ * vecNormSq x + 2 * vecNormSq (x - P *ᵥ x) := by
  let a := P *ᵥ x
  let b := x - a
  have ha : P *ᵥ a = a := by unfold a; rw [mulVec_mulVec, h.p_proj.2]
  have ho : vecInner v a = 0 := by
    unfold a
    rw [← h.p_proj.1.eq, ← vecInner_mulVec_left, hp, hx]
  have h1 := (Complex.re_le_norm _).trans (opNormLe_quad hc a a)
  rw [sub_mulVec, vecInner_sub_right, vecInner_sandwich _ _ h.p_proj.1, ha, vecInner_ketBra,
    ho, mul_zero, sub_zero, isOrthProj_quad_eq_normSq he, mul_assoc, ← sq, vecNorm_sq] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (isOrthProj_mulVec_normSq_le h.p_proj x) hθ)
  have h3 := isOrthProj_mulVec_normSq_le he b
  have h4 := vecNormSq_nonneg (E *ᵥ a - E *ᵥ b)
  rw [vecNormSq_sub] at h4
  have h5 : E *ᵥ x = E *ᵥ a + E *ᵥ b := by unfold b; rw [mulVec_sub]; abel
  rw [isOrthProj_quad_eq_normSq he, h5, vecNormSq_add]
  change _ ≤ _ + 2 * vecNormSq b
  linarith only [h2, h3, h4]

end QuantumStorageAreaLaw.PinEnergy
