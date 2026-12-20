-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy

/-! Normalization of the purified code state and the entropy bound from the lattice volume. -/

public section
namespace QuantumStorageAreaLaw

open Matrix

/-- Each column of the isometry contributes the same squared norm to the purification. -/
theorem purifiedState_unit {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {V : Matrix α (Fin D) ℂ} {P : Matrix α α ℂ}
    (hD : 1 ≤ D) (hV : RangeIsometry V P) : vecNormSq (purifiedState V) = 1 := by
  have hcol (i : Fin D) : ∑ x, ‖V x i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_one] using congrArg (fun M => M i i) hV.iso
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  rw [vecNormSq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [purifiedState, norm_mul, mul_pow, ← Finset.mul_sum, hcol]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg D), hD0]

/-- The reference entropy equals the entropy of the full physical lattice. -/
theorem logD_volume {q L D : ℕ} {V : Matrix (Config (Site L) q) (Fin D) ℂ}
    {P : SpinOp (Site L) q} (hD : 1 ≤ D) (hV : RangeIsometry V P)
    (ent : QuantumEntropyLaws q) :
    Real.log (D : ℝ) ≤ (L : ℝ) ^ 2 * Real.log (q : ℝ) := by
  have hu := purifiedState_unit hD hV
  rw [← ent.ref_max_mixed hD V P hV, ent.purity _ _ hu]
  simpa [subsysCompl, Site, pow_two] using ent.dim_bound (purifiedState V) Finset.univ hu

end QuantumStorageAreaLaw
