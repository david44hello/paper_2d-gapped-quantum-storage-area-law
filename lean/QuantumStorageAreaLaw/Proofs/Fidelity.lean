-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.Consequences
import QuantumStorageAreaLaw.Proofs.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four phases suffice to pass from uniform pure-state fidelity to entanglement fidelity. -/

public section
namespace QuantumStorageAreaLaw
open Matrix
open scoped Kronecker ComplexConjugate
namespace Fidelity

variable {D : ℕ}

private theorem krausSum {α β : Type*} [Fintype α] [Fintype β]
    (K : β → Matrix α α ℂ) (v : α → ℂ) :
    (vecInner v (((∑ a, K a * ketBra v v * (K a)ᴴ)) *ᵥ v)).re =
      ∑ a, ‖star v ⬝ᵥ (K a *ᵥ v)‖ ^ 2 := by
  change (star v ⬝ᵥ ((∑ a, K a * ketBra v v * (K a)ᴴ) *ᵥ v)).re = _
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : K a * ketBra v v * (K a)ᴴ = ketBra (K a *ᵥ v) (K a *ᵥ v) := by
    change K a * vecMulVec v (star v) * (K a)ᴴ = vecMulVec (K a *ᵥ v) (star (K a *ᵥ v))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [e, Frames.rankOneQuad, Complex.ofReal_re, star_dotProduct, norm_star]

private theorem krausTrace (K : Matrix (Fin D) (Fin D) ℂ) :
    star (maxEntangled D) ⬝ᵥ ((K ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *ᵥ maxEntangled D) =
      ((D : ℂ)⁻¹) * ∑ i, K i i := by
  have hr : ((Real.sqrt (D : ℝ) : ℂ)⁻¹) ^ 2 = (D : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply, maxEntangled,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [Finset.mul_sum, apply_ite (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hr]
  ring

theorem identity (N : CPTPMap (Fin D) (Fin D)) :
    channelEntFidelity N =
      ((D : ℝ)⁻¹)^2 * ∑ i, ∑ j, ∑ a, (conj (N.kraus a i i) * N.kraus a j j).re := by
  let K := fun a => N.kraus a ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  have ht : N.applyTensorId (ketBra (maxEntangled D) (maxEntangled D)) =
      ∑ a, K a * ketBra (maxEntangled D) (maxEntangled D) * (K a)ᴴ := by
    simp only [CPTPMap.applyTensorId, K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [channelEntFidelity, ht, krausSum]
  simp only [K, krausTrace, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
  congr 1
  conv_rhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i a =>
    ∑ j, (conj (N.kraus a i i) * N.kraus a j j).re)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

noncomputable def pair (i j : Fin D) (z : ℂ) : Fin D → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (Pi.single i 1 + z • Pi.single j 1)

private theorem pairTest (K : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) (z : ℂ)
    (hz : conj z * z = 1) :
    star (pair i j z) ⬝ᵥ K *ᵥ pair i j z =
      (K i i + K j j + z * K i j + conj z * K j i) / 2 := by
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  simp only [pair, star_smul, star_add, Pi.star_single, star_one, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_single_one, smul_dotProduct, add_dotProduct, dotProduct_smul,
    dotProduct_add, single_dotProduct, Matrix.col_apply, smul_eq_mul]
  field_simp
  linear_combination (2 * K j j) * hz -
    (K i i + K j j + z * K i j + conj z * K j i) * hr

private theorem pairUnit (i j : Fin D) (hij : i ≠ j) (z : ℂ) (hz : conj z * z = 1) :
    vecNormSq (pair i j z) = 1 := by
  apply Complex.ofReal_injective
  have ht := pairTest 1 i j z hz
  rw [one_mulVec, Frames.energy] at ht
  rw [ht]
  simp [hij, Ne.symm hij]

private theorem four (a b c d : ℂ) :
    ‖(a+b+(1:ℂ)*c+conj (1:ℂ)*d)/2‖^2 +
    ‖(a+b+(-1:ℂ)*c+conj (-1:ℂ)*d)/2‖^2 +
    ‖(a+b+Complex.I*c+conj Complex.I*d)/2‖^2 +
    ‖(a+b+(-Complex.I)*c+conj (-Complex.I)*d)/2‖^2 =
    (‖a‖^2 + ‖d‖^2) + (‖c‖^2 + ‖b‖^2) + 2 * (conj a * b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private theorem column (N : CPTPMap (Fin D) (Fin D)) (i j : Fin D) (hij : i ≠ j)
    (k : Fin D) :
    ∑ a, (‖N.kraus a i k‖^2 + ‖N.kraus a j k‖^2) ≤ 1 := by
  have h : ∑ a, ∑ l, ‖N.kraus a l k‖^2 = (1 : ℝ) := by
    apply Complex.ofReal_injective
    have he := congrArg (fun M => M k k) N.trace_preserving
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow, Complex.ofReal_one] using he
  refine le_trans (b := ∑ a, ∑ l, ‖N.kraus a l k‖^2) ?_ h.le
  refine Finset.sum_le_sum fun a _ => ?_
  have hd := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun l => ‖N.kraus a l k‖^2) (Finset.subset_univ ({i,j} : Finset (Fin D)))
    (fun _ _ _ => sq_nonneg _)
  simpa [hij] using hd

private theorem coefficient (N : CPTPMap (Fin D) (Fin D)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ v : Fin D → ℂ, vecNormSq v = 1 → 1 - η ≤ ∑ a, ‖star v ⬝ᵥ N.kraus a *ᵥ v‖^2)
    (i j : Fin D) :
    1 - 2 * η ≤ ∑ a, (conj (N.kraus a i i) * N.kraus a j j).re := by
  by_cases hij : i = j
  · subst j
    have he := h (Pi.single i 1) (by
      unfold vecNormSq
      simp [Pi.single_apply, apply_ite Norm.norm, ite_pow])
    simp only [Pi.star_single, star_one, Matrix.mulVec_single_one, single_dotProduct,
      one_mul, Matrix.col_apply] at he
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have phase (z : ℂ) (hz : conj z * z = 1) :
      1 - η ≤ ∑ a, ‖(N.kraus a i i + N.kraus a j j +
        z * N.kraus a i j + conj z * N.kraus a j i) / 2‖^2 := by
    simpa only [pairTest _ _ _ z hz] using h _ (pairUnit i j hij z hz)
  have hsum := add_le_add (add_le_add (add_le_add (phase 1 (by simp)) (phase (-1) (by simp)))
    (phase Complex.I (by simp))) (phase (-Complex.I) (by simp))
  simp only [← Finset.sum_add_distrib, four] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hci := column N i j hij i
  have hcj := column N i j hij j
  simp only [Finset.sum_add_distrib] at hci hcj
  linarith only [hsum, hci, hcj]

theorem fromPureStates {η : ℝ} (hD : 1 ≤ D) (hη : 0 ≤ η)
    (N : CPTPMap (Fin D) (Fin D))
    (h : ∀ ψ : Fin D → ℂ, vecNormSq ψ = 1 →
        1 - η ≤ (vecInner ψ ((N.apply (ketBra ψ ψ)).mulVec ψ)).re) :
    1 - 2 * η ≤ channelEntFidelity N := by
  simp only [CPTPMap.apply, krausSum] at h
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => coefficient N hη h i j
  rw [identity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end Fidelity

theorem rem_4_11_pure_state_fidelity_proof
    (D : ℕ) (hD : 1 ≤ D) (η : ℝ) (hη : 0 ≤ η) :
    (∀ N : CPTPMap (Fin D) (Fin D),
      (∀ ψ : Fin D → ℂ, vecNormSq ψ = 1 →
        1 - η ≤ (vecInner ψ ((N.apply (ketBra ψ ψ)).mulVec ψ)).re) →
      1 - 2 * η ≤ channelEntFidelity N) ∧
    (∀ F_e : ℝ,
      1 - η ≤ ((D : ℝ) * F_e + 1) / ((D : ℝ) + 1) →
      1 - (((D : ℝ) + 1) / (D : ℝ)) * η ≤ F_e ∧ 1 - 2 * η ≤ F_e) := by
  refine ⟨Fidelity.fromPureStates hD hη, ?_⟩
  intro F h
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0 : ℝ) < D := by linarith
  refine ⟨?_, GeometricStorage.entanglementFidelity hd hη h⟩
  have ha := (le_div_iff₀ (by positivity)).mp h
  field_simp
  nlinarith

end QuantumStorageAreaLaw
