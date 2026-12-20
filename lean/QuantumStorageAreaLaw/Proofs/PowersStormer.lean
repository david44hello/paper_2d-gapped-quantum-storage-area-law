-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Powers--Størmer inequality in finite dimensions. -/

public section
namespace QuantumStorageAreaLaw
open Matrix Unitary
open scoped ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem rotateTrace (U : unitary (Matrix α α ℂ)) (X : Matrix α α ℂ) :
    trace (conjStarAlgAut ℂ _ U X) = trace X := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, Matrix.one_mul]

private theorem rotatePositive (U : unitary (Matrix α α ℂ)) {X : Matrix α α ℂ}
    (hX : X.PosSemidef) : (conjStarAlgAut ℂ _ U X).PosSemidef := by
  exact hX.mul_mul_conjTranspose_same (U : Matrix α α ℂ)

/-- In every orthonormal basis, the sum of absolute diagonal entries of
a Hermitian matrix is bounded by its trace norm. -/
theorem sum_diag_le_traceNorm {X : Matrix α α ℂ} (hX : X.IsHermitian)
    (U : unitary (Matrix α α ℂ)) :
    ∑ i, |((conjStarAlgAut ℂ _ U X) i i).re| ≤ hermTraceNorm hX := by
  let D := diagonal (fun i => Complex.ofReal |hX.eigenvalues i|)
  let B := conjStarAlgAut ℂ _ hX.eigenvectorUnitary D
  have hb : B.trace.re = hermTraceNorm hX := by
    unfold B D
    rw [rotateTrace, trace_diagonal, Complex.re_sum]
    simp [hermTraceNorm]
  have hminus : (B - X).PosSemidef := by
    unfold B
    conv in _ - X => rhs; rw [hX.spectral_theorem]
    rw [← map_sub]
    apply rotatePositive
    unfold D
    rw [diagonal_sub,
      posSemidef_diagonal_iff]
    intro i
    simp [sub_nonneg, le_abs_self]
  have hplus : (B + X).PosSemidef := by
    unfold B
    conv in _ + X => rhs; rw [hX.spectral_theorem]
    rw [← map_add]
    apply rotatePositive
    unfold D
    rw [diagonal_add, posSemidef_diagonal_iff]
    intro i
    simp [← Complex.ofReal_add, Complex.nonneg_iff]
    linarith [neg_le_abs (hX.eigenvalues i)]
  rw [← hb, ← rotateTrace U B, Matrix.trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 := rotatePositive U hminus
  have h2 := rotatePositive U hplus
  rw [map_sub] at h1
  rw [map_add] at h2
  have hp := (Complex.nonneg_iff.mp (h1.diag_nonneg (i := i))).1
  have hm := (Complex.nonneg_iff.mp (h2.diag_nonneg (i := i))).1
  simp only [Matrix.add_apply, Matrix.sub_apply, Complex.sub_re, Complex.add_re] at hp hm
  rw [Matrix.diag_apply, abs_le]
  constructor <;> linarith

omit [DecidableEq α] in
theorem frobenius_trace (X : Matrix α α ℂ) :
    frobNormSq X = (trace (X * Xᴴ)).re := by
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, frobNormSq]

/-- Diagonalize the difference, then use positivity of the two summands
on each eigenvector of the difference. -/
theorem powersStormer (S₁ S₂ : Matrix α α ℂ) (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    frobNormSq (S₁ - S₂) ≤ hermTraceNorm (posSemidef_sq_sub_isHermitian h₁ h₂) := by
  let A := S₁ - S₂
  have hA : A.IsHermitian := h₁.isHermitian.sub h₂.isHermitian
  let U := star hA.eigenvectorUnitary
  let T := conjStarAlgAut ℂ _ U
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hd : T A = D := hA.conjStarAlgAut_star_eigenvectorUnitary
  have hEq : T (S₁*S₁ - S₂*S₂) = T S₁ * D + D * T S₂ := by
    have he : S₁*S₁ - S₂*S₂ = S₁ * A + A * S₂ := by
      unfold A
      rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
    rw [he, map_add, map_mul, map_mul, hd]
  refine le_trans ?_ (sum_diag_le_traceNorm (posSemidef_sq_sub_isHermitian h₁ h₂) U)
  change frobNormSq A ≤ ∑ i, |((T (S₁*S₁ - S₂*S₂)) i i).re|
  rw [frobenius_trace, hA.eq, ← rotateTrace U (A * A), hEq]
  change (trace (T (A * A))).re ≤ _
  rw [map_mul, hd, Matrix.trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have hd' : T S₁ - T S₂ = D := (map_sub T S₁ S₂).symm.trans hd
  have hi := congrArg (fun M => (M i i).re) hd'
  have hp : 0 ≤ ((T S₁) i i).re :=
    (Complex.nonneg_iff.mp ((rotatePositive U h₁).diag_nonneg (i := i))).1
  have hq : 0 ≤ ((T S₂) i i).re :=
    (Complex.nonneg_iff.mp ((rotatePositive U h₂).diag_nonneg (i := i))).1
  simp only [D, diag_apply, Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at hi ⊢
  rw [← hi]
  rcases le_total ((T S₁) i i).re ((T S₂) i i).re with h | h
  · exact le_trans (by nlinarith) (neg_le_abs _)
  · exact le_trans (by nlinarith) (le_abs_self _)

end QuantumStorageAreaLaw
