-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace QuantumStorageAreaLaw

theorem binaryCorrection {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (1 + δ) * binaryEntropy (δ / (1 + δ)) ≤ 2 * Real.log 2 := by
  have hbin (p : ℝ) : binaryEntropy p = Real.binEntropy p := by
    simp only [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog_eq_neg]
    ring
  rw [hbin]
  exact (mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num)))

/-- Charge entropy continuity to the smaller of the physical and reference
registers by expanding the same conditional information in two orders. -/
theorem lem_4_10_cmi_transfer_proof
    {q L D : ℕ} (_hq : 2 ≤ q) (hD : 1 ≤ D)
    (ent : QuantumEntropyLaws q) (hAFW : AFWContinuityInput q ent)
    (ω ω' : Config (Site L) q × Fin D → ℂ)
    (X U : Finset (Site L)) (δ : ℝ)
    (hDisj : Disjoint X U)
    (hω : vecNormSq ω = 1) (hω' : vecNormSq ω' = 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hDist : pureTraceDist ω ω' ≤ δ) :
    |condMutualInfo (ent.S ω) (X, false) (∅, true) (U, false) -
     condMutualInfo (ent.S ω') (X, false) (∅, true) (U, false)| ≤
      4 * δ * min ((X.card : ℝ) * Real.log (q : ℝ)) (Real.log (D : ℝ)) + 4 * Real.log 2 := by
  have h := binaryCorrection hδ0 hδ1
  rcases le_total ((X.card : ℝ) * Real.log (q : ℝ)) (Real.log (D : ℝ)) with hmin | hmin
  · rw [min_eq_left hmin]
    have hu := abs_le.mp (hAFW.cond_cont_phys ω ω' X (U, false) δ hω hω' hDisj hδ0 hδ1 hDist)
    have hf := abs_le.mp (hAFW.cond_cont_phys ω ω' X (U, true) δ hω hω' hDisj hδ0 hδ1 hDist)
    simp only [condMutualInfo, subsysUnion, Finset.empty_union, Finset.union_empty,
      Bool.false_or, Bool.true_or] at hu hf ⊢
    rw [abs_le]
    constructor <;> linarith only [hu.1, hu.2, hf.1, hf.2, h]
  · rw [min_eq_right hmin]
    have hu := abs_le.mp (hAFW.cond_cont_ref hD ω ω' (U, false) δ hω hω' rfl hδ0 hδ1 hDist)
    have hx := abs_le.mp (hAFW.cond_cont_ref hD ω ω' (X ∪ U, false) δ hω hω' rfl hδ0 hδ1 hDist)
    simp only [condMutualInfo, subsysUnion, Finset.empty_union, Finset.union_empty,
      Bool.false_or, Bool.true_or] at hu hx ⊢
    rw [abs_le]
    constructor <;> linarith only [hu.1, hu.2, hx.1, hx.2, h]

end QuantumStorageAreaLaw
