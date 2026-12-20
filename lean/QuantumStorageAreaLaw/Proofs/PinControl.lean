-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.Frame
import QuantumStorageAreaLaw.Proofs.Operators
import Mathlib.Data.Matrix.Basis

/-! Operator norm control of a projection compressed to an orthonormal family. -/

public section
namespace QuantumStorageAreaLaw

open Matrix

/-- Cauchy–Schwarz on each row turns squared entry bounds into an operator bound. -/
private theorem pinMatrixBound {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {κ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ a b, ‖A a b‖ ^ 2 ≤ κ) :
    OpNormLe A ((m : ℝ) * Real.sqrt κ) := by
  refine ⟨by positivity, fun x => ?_⟩
  have row (a : Fin m) : ‖(A *ᵥ x) a‖ ^ 2 ≤ (m * κ) * vecNormSq x := by
    have hr : vecNormSq (star (A a)) ≤ m * κ := by
      unfold vecNormSq
      simpa only [Pi.star_apply, norm_star, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun b _ => h a b)
    have hs := Frames.overlapBound (star (A a)) x
    rw [star_star] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hr (by unfold vecNormSq; positivity))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => row a)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [mul_pow, Real.sq_sqrt hκ, sq, mul_assoc _ _ κ, mul_assoc]
  exact hs

/-- Each entry of a compressed projection is controlled by the diagonal of its column. -/
private theorem pinColumnBound {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {P F : Matrix α α ℂ} {V : Matrix α (Fin m) ℂ}
    (hV : RangeIsometry V P) (hF : IsOrthProj F) (a b : Fin m) :
    ‖(Vᴴ * F * V) a b‖ ^ 2 ≤ ((Vᴴ * F * V) b b).re := by
  let v (j : Fin m) := fun x => V x j
  have hv : vecNormSq (v a) = 1 := by
    apply Complex.ofReal_injective
    rw [← Frames.energy, Complex.ofReal_one]
    change (Vᴴ * V) a a = 1
    rw [hV.iso, Matrix.one_apply_eq]
  rw [Matrix.mul_assoc]
  change ‖star (v a) ⬝ᵥ F *ᵥ v b‖ ^ 2 ≤ (star (v b) ⬝ᵥ F *ᵥ v b).re
  rw [Frames.projectionQuad hF, Complex.ofReal_re]
  simpa only [hv, one_mul] using Frames.overlapBound (v a) (F *ᵥ v b)

open scoped Matrix.Norms.L2Operator in
private theorem pinExpandBound {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {P : Matrix α α ℂ} {V : Matrix α (Fin m) ℂ} (hV : RangeIsometry V P)
    {A : Matrix (Fin m) (Fin m) ℂ} {c : ℝ} (hA : OpNormLe A c) :
    OpNormLe (V * A * Vᴴ) c := by
  have hv : ‖V‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hV.iso, one_pow, cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  rw [opNormLe_iff, l2_opNorm_toEuclideanCLM] at hA ⊢
  calc
    ‖V * A * Vᴴ‖ ≤ ‖V * A‖ * ‖Vᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖V * A‖ := mul_le_of_le_one_right (norm_nonneg _)
      ((l2_opNorm_conjTranspose V).le.trans hv)
    _ ≤ ‖V‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) hv
    _ ≤ c := hA

/-- A projection that accepts one column and rejects the others up to error `κ`
compresses to within `m * √κ` of the corresponding rank-one projection. -/
theorem pinControl {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P E : Matrix α α ℂ) (V : Matrix α (Fin m) ℂ) (i : Fin m) {κ : ℝ}
    (hκ : 0 ≤ κ) (hV : RangeIsometry V P) (hE : IsOrthProj E)
    (hi : 1 - κ ≤ (vecInner (fun x => V x i) (E.mulVec (fun x => V x i))).re)
    (hj : ∀ j : Fin m, j ≠ i →
      (vecInner (fun x => V x j) (E.mulVec (fun x => V x j))).re ≤ κ) :
    OpNormLe (P * E * P - ketBra (fun x => V x i) (fun x => V x i))
      ((m : ℝ) * Real.sqrt κ) := by
  let B := Vᴴ * E * V
  have diag (j : Fin m) :
      B j j = vecInner (fun x => V x j) (E.mulVec (fun x => V x j)) := by
    unfold B
    rw [Matrix.mul_assoc]
    rfl
  have hcompress : P * E * P = V * B * Vᴴ := by
    rw [← hV.range_eq]
    simp only [B, Matrix.mul_assoc]
  have hket : ketBra (fun x => V x i) (fun x => V x i) =
      V * Matrix.single i i (1 : ℂ) * Vᴴ := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [ketBra]
    · intro j _ hji
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hji, zero_mul]
    · simp
  rw [hcompress, hket, ← Matrix.sub_mul, ← Matrix.mul_sub]
  apply pinExpandBound hV
  apply pinMatrixBound hκ
  intro a b
  rw [Matrix.sub_apply]
  by_cases hb : b = i
  · subst b
    -- On the selected column the error is the negative compression of the complement.
    have hId : IsIdempotentElem E := hE.2
    have hF : IsOrthProj (1 - E) := ⟨isHermitian_one.sub hE.1, hId.one_sub.eq⟩
    have h := pinColumnBound hV hF a i
    have hcomp : Vᴴ * (1 - E) * V = 1 - B := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hV.iso]
    rw [hcomp, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Complex.sub_re, Complex.one_re, diag] at h
    have hsingle : (Matrix.single i i (1 : ℂ)) a i =
        (1 : Matrix (Fin m) (Fin m) ℂ) a i := by
      simp [Matrix.single_apply, Matrix.one_apply, eq_comm]
    rw [hsingle, norm_sub_rev]
    exact h.trans (sub_le_comm.mp hi)
  · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb), sub_zero]
    refine (pinColumnBound hV hE a b).trans ?_
    change (B b b).re ≤ κ
    rw [diag]
    exact hj b hb

end QuantumStorageAreaLaw
