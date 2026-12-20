-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

public section
namespace QuantumStorageAreaLaw

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- The reciprocal, extended by zero at zero, is continuous on the finite spectrum. -/
private theorem existsPolarInverse {α : Type*} [Fintype α] [DecidableEq α]
    {T : Matrix α α ℂ} (hT : T.IsHermitian) :
    ∃ R : Matrix α α ℂ, R.IsHermitian ∧ T * T * R = T ∧ R * T ≤ 1 := by
  let f : ℝ → ℝ := fun x => x⁻¹
  have hf : ContinuousOn f (spectrum ℝ T) := T.finite_real_spectrum.continuousOn f
  have hid := cfc_id' ℝ T hT.isSelfAdjoint
  refine ⟨cfc f T, cfc_predicate f T, ?_, ?_⟩
  · calc
      T * T * cfc f T = cfc (fun x => x * x * f x) T := by
        rw [cfc_mul (fun x => x * x) f T (hg := hf),
          cfc_mul (fun x : ℝ => x) (fun x => x), hid]
      _ = cfc (fun x : ℝ => x) T := cfc_congr fun x _ => mul_self_mul_inv x
      _ = T := hid
  · have h := cfc_mul f (fun x => x) T hf
    rw [hid] at h
    rw [← h]
    exact cfc_le_one _ _ fun _ _ => inv_mul_le_one

private theorem norm_le_one_of_mul_conjTranspose_le_one {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {W : Matrix α β ℂ} (h : W * Wᴴ ≤ 1) : ‖W‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow, sq, ← l2_opNorm_conjTranspose W, ← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_conjTranspose]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_self_mul_conjTranspose W).nonneg).mpr h

/-- The positive square root of a sum of Gram matrices can be recovered by
pairing each member of the family with a contraction. -/
theorem polarFamily {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Fintype ι] (A : ι → Matrix α β ℂ) :
    ∃ (T : Matrix α α ℂ) (W : ι → Matrix α β ℂ),
      T.PosSemidef ∧ T * T = ∑ i, A i * (A i)ᴴ ∧
      (∀ i, ‖W i‖ ≤ 1) ∧ T = ∑ i, A i * (W i)ᴴ := by
  let S := ∑ i, A i * (A i)ᴴ
  have hA (i : ι) : 0 ≤ A i * (A i)ᴴ := (posSemidef_self_mul_conjTranspose _).nonneg
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hA i
  let T := CFC.sqrt S
  have hT : T.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have hsq : T * T = S := CFC.sqrt_mul_sqrt_self S hS
  obtain ⟨R, hR, hSR, hRT⟩ := existsPolarInverse hT.isHermitian
  rw [hsq] at hSR
  refine ⟨T, fun i => R * A i, hT, hsq, ?_, ?_⟩
  · intro i
    apply norm_le_one_of_mul_conjTranspose_le_one
    have hi : A i * (A i)ᴴ ≤ S :=
      Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
    calc
      R * A i * (R * A i)ᴴ = R * (A i * (A i)ᴴ) * R := by
        simp only [conjTranspose_mul, hR.eq, Matrix.mul_assoc]
      _ ≤ R * S * R := hR.isSelfAdjoint.conjugate_le_conjugate hi
      _ = R * T := by rw [Matrix.mul_assoc, hSR]
      _ ≤ 1 := hRT
  · rw [← hSR]
    simp only [S, Matrix.sum_mul, conjTranspose_mul, hR.eq, Matrix.mul_assoc]

end QuantumStorageAreaLaw
