-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QuantumStorageAreaLaw.Proofs.Discrimination
import Mathlib.Tactic.Linarith

/-! Separating one vector from a family via the sum of the other reduced states. -/

public section
namespace QuantumStorageAreaLaw
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]

/-- Bound the overlap of square roots by the sum of contraction tests. -/
private theorem overlap_family (A : Matrix α β ℂ) (B : ι → Matrix α β ℂ)
    {S T : Matrix α α ℂ} {W : Matrix α β ℂ} {Y : ι → Matrix α β ℂ}
    (hs : S.IsHermitian) (hs' : S = A * Wᴴ) (ht' : T = ∑ i, B i * (Y i)ᴴ)
    (hw : ‖W‖ ≤ 1) (hy : ∀ i, ‖Y i‖ ≤ 1) {ξ : ℝ}
    (htest : ∀ i (R : Matrix β β ℂ), ‖R‖ ≤ 1 → ‖trace (Aᴴ * B i * R)‖ ≤ ξ) :
    (trace (S*T)).re ≤ Fintype.card ι * ξ := by
  have h : S = W * Aᴴ := by
    conv_lhs => rw [← hs.eq, hs', conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, ht', Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine le_trans (b := ∑ _ : ι, ξ) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  have hn : ‖(Y i)ᴴ * W‖ ≤ 1 := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (hy _)
  have he : trace (W * Aᴴ * (B i * (Y i)ᴴ)) = trace (Aᴴ * B i * ((Y i)ᴴ * W)) := by
    rw [Matrix.mul_assoc, trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact (Complex.re_le_norm _).trans (htest i _ hn)

/-- The test is obtained from the positive spectral subspace of the difference
of Gram matrices. The other states need no normalization. -/
theorem gram_test (A : Matrix α β ℂ) (B : ι → Matrix α β ℂ)
    {S T : Matrix α α ℂ} {W : Matrix α β ℂ} {Y : ι → Matrix α β ℂ}
    (hs : S.PosSemidef) (hS : S*S = A*Aᴴ) (hs' : S = A * Wᴴ)
    (ht : T.PosSemidef) (hT : T*T = ∑ i, B i * (B i)ᴴ) (ht' : T = ∑ i, B i * (Y i)ᴴ)
    (hw : ‖W‖ ≤ 1) (hy : ∀ i, ‖Y i‖ ≤ 1) {ξ : ℝ}
    (htest : ∀ i (R : Matrix β β ℂ), ‖R‖ ≤ 1 → ‖trace (Aᴴ * B i * R)‖ ≤ ξ)
    (hA : (trace (A*Aᴴ)).re = 1) :
    ∃ E : Matrix α α ℂ, IsOrthProj E ∧
      1 - Fintype.card ι * ξ ≤ (trace (E * (A*Aᴴ))).re ∧
      ∀ j, (trace (E * (B j * (B j)ᴴ))).re ≤ Fintype.card ι * ξ := by
  obtain ⟨E, he, herr⟩ := discriminate hs ht
  replace herr := herr.trans (overlap_family A B hs.isHermitian hs' ht' hw hy htest)
  rw [hS, hA, hT, Matrix.mul_sum, trace_sum, Complex.re_sum] at herr
  have hpos (i : ι) : 0 ≤ (trace (E * (B i * (B i)ᴴ))).re :=
    projected_trace_nonneg he (posSemidef_self_mul_conjTranspose _)
  refine ⟨E, he, ?_, ?_⟩
  · have hp := Finset.sum_nonneg (s := Finset.univ) fun i _ => hpos i
    linarith only [hp, herr]
  intro j
  have htj := Finset.single_le_sum (s := Finset.univ) (fun i _ => hpos i) (Finset.mem_univ j)
  have he' : IsOrthProj (1 - E) := ⟨isHermitian_one.sub he.1,
    (show IsIdempotentElem E from he.2).one_sub.eq⟩
  have hrest := projected_trace_nonneg he' (posSemidef_self_mul_conjTranspose A)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hA] at hrest
  linarith only [hrest, herr, htj]

end QuantumStorageAreaLaw
