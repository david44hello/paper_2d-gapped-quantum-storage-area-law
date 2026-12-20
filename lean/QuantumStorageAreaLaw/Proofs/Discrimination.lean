-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.PowersStormer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Binary discrimination of two unnormalized positive matrices. -/

public section
namespace QuantumStorageAreaLaw
open Matrix Unitary
open scoped ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Projecting onto the nonnegative eigenspaces realizes the positive part
of the trace. No equal-trace normalization is needed. -/
theorem positive_test {X : Matrix α α ℂ} (h : X.IsHermitian) :
    ∃ E : Matrix α α ℂ, IsOrthProj E ∧
      2 * (trace (E * X)).re = (trace X).re + hermTraceNorm h := by
  let χ : α → ℂ := fun i => if 0 ≤ h.eigenvalues i then 1 else 0
  let U := h.eigenvectorUnitary
  let T := conjStarAlgAut ℂ _ U
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  have hd : X = T D := h.spectral_theorem
  have ht (A : Matrix α α ℂ) : trace (T A) = trace A := by
    unfold T
    rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, Matrix.one_mul]
  have hpr : IsOrthProj (diagonal χ) := by
    constructor
    · rw [IsHermitian]
      ext i j
      by_cases h : i = j
      · subst j
        simp [χ, apply_ite star]
      · simp [h, Ne.symm h]
    · rw [diagonal_mul_diagonal]
      congr 1
      funext i
      unfold χ
      split <;> simp
  refine ⟨T (diagonal χ), ⟨?_, ?_⟩, ?_⟩
  · exact (show IsSelfAdjoint (diagonal χ) from hpr.1).map T
  · rw [← map_mul, hpr.2]
  have he : trace (T (diagonal χ) * X) = trace (diagonal χ * D) := by
    rw [hd, ← map_mul, ht]
  have hx : trace X = trace D := hd ▸ ht D
  rw [he, hx]
  unfold D hermTraceNorm
  rw [diagonal_mul_diagonal, trace_diagonal, trace_diagonal, Complex.re_sum,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold χ
  split
  · next hp => simp [abs_of_nonneg hp, two_mul]
  · next hn => simp [abs_of_neg (lt_of_not_ge hn)]

theorem projected_trace_nonneg {E A : Matrix α α ℂ} (he : IsOrthProj E)
    (ha : A.PosSemidef) : 0 ≤ (trace (E * A)).re := by
  have hm := (ha.mul_mul_conjTranspose_same E).trace_nonneg
  rw [he.1.eq, trace_mul_cycle, he.2] at hm
  exact (Complex.nonneg_iff.mp hm).1

/-- A single projective test controls the sum of both errors by the overlap
of positive square roots. -/
theorem discriminate {S T : Matrix α α ℂ} (hs : S.PosSemidef) (ht : T.PosSemidef) :
    ∃ E : Matrix α α ℂ, IsOrthProj E ∧
      (trace (S*S)).re - (trace (E * (S*S))).re + (trace (E * (T*T))).re ≤
        (trace (S*T)).re := by
  obtain ⟨E, he, htst⟩ := positive_test (posSemidef_sq_sub_isHermitian hs ht)
  refine ⟨E, he, ?_⟩
  have hf := powersStormer S T hs ht
  rw [frobenius_trace, conjTranspose_sub, hs.isHermitian.eq, ht.isHermitian.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, trace_mul_comm T S,
    Complex.sub_re, Complex.sub_re, Complex.sub_re] at hf
  rw [Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re] at htst
  linarith

end QuantumStorageAreaLaw
