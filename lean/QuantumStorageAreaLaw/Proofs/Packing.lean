-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Packing for noncommuting operator pairs. -/

public section
namespace GeometricStorage
open Metric Set MeasureTheory Module
open scoped Function

/-- A volume estimate in the given norm, without passing to an equivalent norm. -/
theorem unitBallPacking {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (p : ι → E) {r : ℝ} (hr : 0 < r)
    (hu : ∀ i, ‖p i‖ ≤ 1) (hd : ∀ i j, i ≠ j → r + r ≤ ‖p i - p j‖) :
    (Fintype.card ι : ℝ) ≤ (1 + 1 / r) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let V := μ.real (ball (0 : E) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  let balls := fun i => ball (p i) r
  have hdis : Pairwise (Disjoint on balls) := by
    intro i j hij
    exact ball_disjoint_ball (by rw [dist_eq_norm]; exact hd _ _ hij)
  have hsub : (⋃ i, balls i) ⊆ ball (0 : E) (r + 1) :=
    iUnion_subset fun i => ball_subset_ball' (by
      rw [dist_zero_right]
      exact add_le_add le_rfl (hu i))
  have hscale (x : E) (t : ℝ) (ht : 0 < t) :
      μ.real (ball x t) = t ^ finrank ℝ E * V := by
    rw [measureReal_def, μ.addHaar_ball_of_pos _ ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
    rfl
  have h := measureReal_mono (μ := μ) hsub measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne), hscale _ _ (by positivity)] at h
  simp only [balls, hscale _ _ hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hr (finrank ℝ E)) hV)
  refine h.trans_eq ?_
  rw [← mul_assoc, ← mul_pow, add_mul, one_mul, one_div, inv_mul_cancel₀ hr.ne']

/-- A single witness from each pair suffices. If the second witnesses were close,
the first operator of one pair could not distinguish them by their commutators. -/
theorem commutatorPacking {E ι : Type*} [NormedRing E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (A B : ι → E) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hbad : ∀ i, δ < ‖A i * B i - B i * A i‖)
    (hcross : ∀ i j, i ≠ j → ‖A i * B j - B j * A i‖ ≤ δ / 4) :
    (Fintype.card ι : ℝ) ≤ (1 + 16 / δ) ^ finrank ℝ E := by
  have hs : 0 < δ / 16 := by positivity
  rw [show 16 / δ = 1 / (δ / 16) by field_simp]
  apply unitBallPacking B hs hB
  intro i j hij
  have h₁ := (norm_mul_le (A i) (B i - B j)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hA i))
  have h₂ := (norm_mul_le (B i - B j) (A i)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hA i))
  have h₃ := (norm_sub_le (A i * (B i - B j)) ((B i - B j) * A i)).trans
    (add_le_add h₁ h₂)
  rw [mul_sub, sub_mul, sub_sub_sub_comm] at h₃
  have ht := norm_sub_norm_le (A i * B i - B i * A i) (A i * B j - B j * A i)
  linarith only [h₃, ht, hbad i, hcross i j hij, hδ]

end GeometricStorage
