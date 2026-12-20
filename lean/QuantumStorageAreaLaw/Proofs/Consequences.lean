-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric and small-error consequences of the storage estimates. -/

public section
namespace GeometricStorage

/-- An inscribed square using strictly fewer than the distance many sites.
The lower bound uses the integrality of the distance. -/
theorem inscribedSquare {d L : ℕ} (hd : 2 ≤ d) (hL : d ≤ L ^ 2) :
    ∃ R : ℕ, 1 ≤ R ∧ R ≤ L ∧ R ^ 2 < d ∧ d ≤ 4 * R ^ 2 := by
  let R := Nat.sqrt (d - 1)
  have hR : 0 < R := Nat.sqrt_pos.mpr (by omega)
  have hsmall : R ^ 2 < d := Nat.lt_of_le_of_lt (Nat.sqrt_le' _) (by omega)
  have hbig : d ≤ (R + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' (d - 1)
    change d - 1 < (R + 1) ^ 2 at this
    omega
  refine ⟨R, hR, ?_, hsmall, hbig.trans ?_⟩
  · have := Nat.sqrt_le_sqrt (show d - 1 ≤ L ^ 2 by omega)
    rwa [Nat.sqrt_eq'] at this
  · calc
      (R + 1) ^ 2 ≤ (2 * R) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 4 * R ^ 2 := by ring

/-- Reduction from square erasure to Hamming distance, including trivial codes.
The dimension estimate handles distance one. -/
theorem hammingBound {d L : ℕ} {z C logq : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ logq) (hvol : z ≤ (L : ℝ) ^ 2 * logq)
    (hfull : d ≤ L ^ 2 ∨ z = 0)
    (hsquare : ∀ R : ℕ, 1 ≤ R → R ≤ L → R ^ 2 < d → z ≤ C * ((L : ℝ) / R) ^ 2) :
    z * d ≤ max logq (4 * C) * (L : ℝ) ^ 2 := by
  rcases hfull with hL | rfl
  · by_cases hd : 2 ≤ d
    · obtain ⟨R, hR, hRL, hsmall, hbig⟩ := inscribedSquare hd hL
      have hR' : (0 : ℝ) < R := by exact_mod_cast hR
      have hbig' : (d : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by exact_mod_cast hbig
      calc
        z * d ≤ C * ((L : ℝ) / R) ^ 2 * d :=
          mul_le_mul_of_nonneg_right (hsquare R hR hRL hsmall) (by positivity)
        _ ≤ C * ((L : ℝ) / R) ^ 2 * (4 * (R : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hbig' (by positivity)
        _ = 4 * C * (L : ℝ) ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
      calc
        z * d ≤ (L : ℝ) ^ 2 * logq * 1 :=
          mul_le_mul hvol hd' (by positivity) (by positivity)
        _ = logq * (L : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [zero_mul]
    exact mul_nonneg (hq.trans (le_max_left _ _)) (sq_nonneg _)

/-- From the channel average fidelity identity and the uniform overlap lower bound. -/
theorem entanglementFidelity {D η Fe : ℝ} (hD : 1 ≤ D) (hη : 0 ≤ η)
    (havg : 1 - η ≤ (D * Fe + 1) / (D + 1)) : 1 - 2 * η ≤ Fe := by
  have hD' : 0 < D := by linarith
  have ha := (le_div_iff₀ (show 0 < D + 1 by linarith)).mp havg
  apply le_of_mul_le_mul_left _ hD'
  nlinarith [mul_nonneg (sub_nonneg.mpr hD) hη]

/-- The two ways to absorb the dimension-dependent correction. -/
theorem absorbError {z C M R ε : ℝ}
    (hz : 0 ≤ z) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (h : z ≤ C * M * (1 + Real.sqrt ε * min (R ^ 2) z))
    (hsmall : Real.sqrt ε * R ^ 2 ≤ 1 ∨ C * Real.sqrt ε * M ≤ 1 / 2) :
    z ≤ 2 * C * M := by
  rcases hsmall with ha | hb
  · have hmin := mul_le_mul_of_nonneg_left (min_le_left (R ^ 2) z) (Real.sqrt_nonneg ε)
    exact h.trans ((mul_le_mul_of_nonneg_left
      (show 1 + Real.sqrt ε * min (R ^ 2) z ≤ 2 by linarith) (mul_nonneg hC hM)).trans_eq
        (by ring))
  · have hmin := mul_le_mul_of_nonneg_left (min_le_right (R ^ 2) z) (Real.sqrt_nonneg ε)
    have hh := mul_le_mul_of_nonneg_left hmin (mul_nonneg hC hM)
    linarith only [hh, h, mul_le_mul_of_nonneg_right hb hz]

theorem inverseFourth {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 < R)
    (h : ε ≤ 1 / R ^ 4) : Real.sqrt ε * R ^ 2 ≤ 1 := by
  have ht := (le_div_iff₀ (by positivity : 0 < R ^ 4)).mp h
  have hs : (Real.sqrt ε * R ^ 2) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hε, ← pow_mul]
    exact ht
  nlinarith

theorem macroRatio {L R c : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hc : 0 < c)
    (h : c * L ≤ R) : (L / R) ^ 2 ≤ 1 / c ^ 2 := by
  rw [← one_pow 2, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hR hc).mpr (by linarith)) _

theorem degeneracyBound {D L R c C : ℝ} (hD : 0 < D)
    (hL : 0 ≤ L) (hR : 0 < R) (hc : 0 < c) (h : c * L ≤ R) (hC : 0 ≤ C)
    (hbound : Real.log D ≤ C * (L / R) ^ 2) : D ≤ Real.exp (C / c ^ 2) := by
  rw [← Real.log_le_iff_le_exp hD]
  exact hbound.trans ((mul_le_mul_of_nonneg_left (macroRatio hL hR hc h) hC).trans_eq
    (by ring))

end GeometricStorage
