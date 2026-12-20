-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.Packing
import QuantumStorageAreaLaw.Proofs.NearDiagonal
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith

public section
namespace QuantumStorageAreaLaw

open Matrix GeometricStorage WithLp

theorem vecNormSq_toLp {α : Type*} [Fintype α] (x : α → ℂ) :
    vecNormSq x = ‖(toLp 2 x : EuclideanSpace ℂ α)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem opNormLe_iff {α : Type*} [Fintype α] [DecidableEq α]
    {K : Matrix α α ℂ} {c : ℝ} :
    OpNormLe K c ↔ ‖toEuclideanCLM (n := α) (𝕜 := ℂ) K‖ ≤ c := by
  let T := toEuclideanCLM (n := α) (𝕜 := ℂ) K
  constructor
  · rintro ⟨hc, hK⟩
    apply T.opNorm_le_bound hc
    intro x
    have h := hK (ofLp x)
    rw [vecNormSq_toLp, vecNormSq_toLp, ← mul_pow, ← toEuclideanCLM_toLp] at h
    exact le_of_sq_le_sq h (mul_nonneg hc (norm_nonneg _))
  · intro h
    refine ⟨(norm_nonneg _).trans h, ?_⟩
    intro v
    rw [vecNormSq_toLp, vecNormSq_toLp, ← mul_pow, ← toEuclideanCLM_toLp]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) _

/-- Disjoint balls around a single operator from each pair give the packing count. -/
theorem lem_5_3_packing_proof
    {m g N : ℕ} (hm : m ≤ g) (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (K K' : Fin N → Matrix (Fin m) (Fin m) ℂ)
    (_hKh : ∀ k, (K k).IsHermitian) (hKn : ∀ k, OpNormLe (K k) 1)
    (_hK'h : ∀ k, (K' k).IsHermitian) (hK'n : ∀ k, OpNormLe (K' k) 1)
    (hBad : ∀ k, ¬ OpNormLe (K k * K' k - K' k * K k) δ)
    (hCross : ∀ k l, k ≠ l → OpNormLe (K k * K' l - K' l * K k) (δ / 4)) :
    (N : ℝ) ≤ (1 + 16 / δ) ^ (2 * g ^ 2) := by
  let T := toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
  have hp := commutatorPacking (fun i => T (K i)) (fun i => T (K' i)) hδ0
    (fun i => opNormLe_iff.mp (hKn i)) (fun i => opNormLe_iff.mp (hK'n i))
    (by
      intro i
      rw [← map_mul, ← map_mul, ← map_sub]
      exact lt_of_not_ge (fun h => hBad i (opNormLe_iff.mpr h)))
    (by
      intro i j hij
      rw [← map_mul, ← map_mul, ← map_sub]
      exact opNormLe_iff.mp (hCross i j hij))
  rw [Fintype.card_fin, finrank_real_of_complex, ← T.toAlgEquiv.toLinearEquiv.finrank_eq,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hp
  refine hp.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) ?_)
  simpa [pow_two, mul_assoc] using Nat.mul_le_mul_left 2 (Nat.mul_le_mul hm hm)

/-- Convert the uniform joint-basis estimate to the matrix statement. -/
theorem lem_5_4_near_diag_proof (η : ℝ) (hη : 0 < η) (g : ℕ) (_hg : 1 ≤ g) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ (m : ℕ), m ≤ g →
      ∀ (𝒦 : Set (Matrix (Fin m) (Fin m) ℂ)),
        (∀ K ∈ 𝒦, K.IsHermitian ∧ OpNormLe K 1) →
        (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, OpNormLe (K * K' - K' * K) δ₁) →
        ∃ U : Matrix (Fin m) (Fin m) ℂ,
          Uᴴ * U = 1 ∧
          ∀ K ∈ 𝒦, ∀ i j : Fin m, i ≠ j →
            ‖(Uᴴ * K * U) i j‖ ≤ η := by
  obtain ⟨δ, hd, h⟩ := nearDiagonalUniform g hη
  refine ⟨δ, hd, ?_⟩
  intro m hm S hs hc
  let T := toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
  obtain ⟨b, hb⟩ := h m hm (T '' S) (by
    rintro _ ⟨K, hk, rfl⟩
    exact ⟨(show IsSelfAdjoint K from (hs K hk).1).map T, opNormLe_iff.mp (hs K hk).2⟩) (by
    rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩
    rw [← map_mul, ← map_mul, ← map_sub]
    exact opNormLe_iff.mp (hc _ ha _ hb))
  let U := Matrix.of fun i j => b j i
  refine ⟨U, ?_, ?_⟩
  · ext i j
    simpa only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, mul_comm] using b.inner_eq_ite i j
  · intro K hk i j hij
    have hi := hb (T K) ⟨K, hk, rfl⟩ i j hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM] at hi
    rw [Matrix.mul_assoc]
    simpa only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, mul_comm] using hi

end QuantumStorageAreaLaw
