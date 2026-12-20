-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.ExactStorage
import QuantumStorageAreaLaw.Proofs.Consequences
import QuantumStorageAreaLaw.Proofs.Purification
import QuantumStorageAreaLaw.Proofs.StorageGeometry

/-! Degeneracy and Hamming distance bounds from square erasure correctability. -/

public section
namespace QuantumStorageAreaLaw

open Matrix

private theorem supportedOn_univ {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    (A : SpinOp Λ q) : OpSupportedOn Finset.univ A := by
  let extend (x : Config (Finset.univ : Finset Λ) q) : Config Λ q :=
    fun z => x ⟨z, Finset.mem_univ z⟩
  refine ⟨A.submatrix extend extend, ?_⟩
  ext x y
  simp [embedOp, extend]

/-- Correctability of the whole system forces every logical operator to be scalar. -/
private theorem scalar_of_correctable_univ {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {q D : ℕ} {P : SpinOp Λ q} {V : Matrix (Config Λ q) (Fin D) ℂ}
    (hc : IsCorrectable P Finset.univ) (hV : RangeIsometry V P)
    (M : Matrix (Fin D) (Fin D) ℂ) : ∃ c : ℂ, M = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  have hPV : P * V = V := by rw [← hV.range_eq, Matrix.mul_assoc, hV.iso, Matrix.mul_one]
  have hVP : Vᴴ * P = Vᴴ := by rw [← hV.range_eq, ← Matrix.mul_assoc, hV.iso, Matrix.one_mul]
  obtain ⟨O, hO⟩ := supportedOn_univ (V * M * Vᴴ)
  obtain ⟨c, h⟩ := hc O
  rw [← hO, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hPV, Matrix.mul_assoc _ Vᴴ, hVP] at h
  refine ⟨c, ?_⟩
  calc
    M = Vᴴ * (V * M * Vᴴ) * V := by
      rw [Matrix.mul_assoc V M, ← Matrix.mul_assoc, hV.iso, Matrix.one_mul,
        Matrix.mul_assoc, hV.iso, Matrix.mul_one]
    _ = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      rw [h, Matrix.mul_smul, hVP, Matrix.smul_mul, hV.iso]

/-- A nonzero code that corrects erasure of the entire system has dimension one. -/
theorem IsCorrectable.univ_dim_eq_one {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {q D : ℕ} {P : SpinOp Λ q} {V : Matrix (Config Λ q) (Fin D) ℂ}
    (hc : IsCorrectable P Finset.univ) (hD : 1 ≤ D) (hV : RangeIsometry V P) : D = 1 := by
  refine le_antisymm ?_ hD
  by_contra! h
  let i : Fin D := ⟨0, hD⟩
  let j : Fin D := ⟨1, h⟩
  have hij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  obtain ⟨c, he⟩ := scalar_of_correctable_univ hc hV (Matrix.of fun _ _ => 1)
  simpa [Matrix.one_apply, hij] using congrArg (fun M => M i j) he

/-- Correctability on squares of macroscopic side length bounds the degeneracy uniformly. -/
theorem thm_1_1_const_degeneracy_of_pin (pin : ExactPinLemma)
    (q ρ : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J Δ) Δ Δ ent) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : ℝ), 0 < c → c ≤ 1 →
      ∀ (geom : Geometry) (L R D : ℕ) (E₀ : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin D) ℂ),
        1 ≤ R → R ≤ L → 1 ≤ D →
        c * (L : ℝ) ≤ (R : ℝ) →
        HasGappedBand H.toMatrix P E₀ 0 Δ D →
        RangeIsometry V P →
        (∀ Q : Finset (Site L), IsSquare geom L R Q → IsCorrectable P Q) →
        (D : ℝ) ≤ Real.exp (C / c ^ 2) := by
  obtain ⟨C, hC, storage⟩ := thm_1_1_exact_storage_of_pin pin q ρ J Δ hq hρ hJ hΔ ent hI1
  refine ⟨C, hC, ?_⟩
  intro c hc _ geom L R D E₀ H P V hR hRL hD hscale hband hV hcorr
  exact GeometricStorage.degeneracyBound (Nat.cast_pos.mpr hD) (Nat.cast_nonneg L)
    (Nat.cast_pos.mpr hR) hc hscale hC.le
    (storage geom L R D E₀ H P V hR hRL hD hband hV hcorr)

/-- Correctability below distance `d` bounds the product of encoded bits and distance. -/
theorem thm_1_1_hamming_tradeoff_of_pin (pin : ExactPinLemma)
    (q ρ : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J Δ) Δ Δ ent) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (geom : Geometry) (L d D : ℕ) (E₀ : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin D) ℂ),
        1 ≤ L → 1 ≤ d → 1 ≤ D →
        HasGappedBand H.toMatrix P E₀ 0 Δ D →
        RangeIsometry V P →
        (∀ Q : Finset (Site L), Q.card < d → IsCorrectable P Q) →
        (Real.log (D : ℝ) / Real.log 2) * (d : ℝ) ≤ C' * ((L : ℝ) ^ 2) := by
  obtain ⟨C, hC, storage⟩ := thm_1_1_exact_storage_of_pin pin q ρ J Δ hq hρ hJ hΔ ent hI1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast Nat.lt_of_succ_le hq)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max (Real.log (q : ℝ)) (4 * C) / Real.log 2,
    div_pos (lt_max_of_lt_left hlogq) hlog2, ?_⟩
  intro geom L d D E₀ H P V _ _ hD hband hV hcorr
  have hfull : d ≤ L ^ 2 ∨ Real.log (D : ℝ) = 0 := by
    rcases le_or_gt d (L ^ 2) with hd | hd
    · exact Or.inl hd
    have hu := hcorr Finset.univ (by simpa [Site, pow_two] using hd)
    exact Or.inr (by rw [hu.univ_dim_eq_one hD hV, Nat.cast_one, Real.log_one])
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (GeometricStorage.hammingBound hC.le hlogq.le
    (logD_volume hD hV ent) hfull ?_) hlog2.le
  intro R hR hRL hsmall
  exact storage geom L R D E₀ H P V hR hRL hD hband hV
    (fun Q hs => hcorr Q ((hs.card_le_sq hRL).trans_lt hsmall))

end QuantumStorageAreaLaw
