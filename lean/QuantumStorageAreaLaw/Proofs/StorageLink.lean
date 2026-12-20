-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.ExactPin
public import QuantumStorageAreaLaw.Proofs.ApproxPins
public import QuantumStorageAreaLaw.Proofs.ExactStorage
public import QuantumStorageAreaLaw.Proofs.Hamming
public import QuantumStorageAreaLaw.Proofs.ApproxStorage

/-!
# Instantiated storage theorem proofs (Theorems 1.1 and 1.2)

Connects the parameterized storage assemblies in `ExactStorage`, `Hamming`, and `ApproxStorage`
to the unconditional exterior-pin lemmas `lem_4_2_exact_pin_proof`, `lem_4_8_approx_pin_proof`,
and `lem_4_9_approx_spectral_proof`.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

theorem thm_1_1_exact_storage_proof
    (q ρ : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J Δ) Δ Δ ent) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (geom : Geometry) (L R D : ℕ) (E₀ : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin D) ℂ),
        1 ≤ R → R ≤ L → 1 ≤ D →
        HasGappedBand H.toMatrix P E₀ 0 Δ D →
        RangeIsometry V P →
        (∀ Q : Finset (Site L), IsSquare geom L R Q → IsCorrectable P Q) →
        Real.log (D : ℝ) ≤ C * ((L : ℝ) / (R : ℝ)) ^ 2 :=
  thm_1_1_exact_storage_of_pin (@lem_4_2_exact_pin_proof) q ρ J Δ hq hρ hJ hΔ ent hI1

theorem thm_1_1_const_degeneracy_proof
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
        (D : ℝ) ≤ Real.exp (C / c ^ 2) :=
  thm_1_1_const_degeneracy_of_pin (@lem_4_2_exact_pin_proof) q ρ J Δ hq hρ hJ hΔ ent hI1

theorem thm_1_1_hamming_tradeoff_proof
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
        (Real.log (D : ℝ) / Real.log 2) * (d : ℝ) ≤ C' * ((L : ℝ) ^ 2) :=
  thm_1_1_hamming_tradeoff_of_pin (@lem_4_2_exact_pin_proof) q ρ J Δ hq hρ hJ hΔ ent hI1

theorem thm_1_2_approx_storage_proof
    (q ρ : ℕ) (J Δ W : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ) (hW : 0 ≤ W)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J (W + Δ)) (Δ / 2) (2 * W + Δ) ent)
    (hAFW : AFWContinuityInput q ent) :
    ∃ (C εStar : ℝ), 0 < C ∧ 0 < εStar ∧
      (∀ (geom : Geometry) (L R D : ℕ) (E₀ w ε : ℝ)
         (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
         (V : Matrix (Config (Site L) q) (Fin D) ℂ),
         1 ≤ R → R ≤ L → 1 ≤ D →
         0 ≤ w → w ≤ W → 0 ≤ ε → ε ≤ εStar →
         HasGappedBand H.toMatrix P E₀ w Δ D →
         RangeIsometry V P →
         (∀ Q : Finset (Site L), IsSquare geom L R Q →
           ∃ dec : CPTPMap (Config {z : Site L // z ∉ Q} q) (Fin D),
             1 - ε ≤ entFidelity V Q dec) →
         Real.log (D : ℝ) ≤
           C * ((L : ℝ) / (R : ℝ)) ^ 2 *
             (1 + Real.sqrt ε * min ((R : ℝ) ^ 2) (Real.log (D : ℝ)))) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ (L R D : ℕ) (ε : ℝ),
          1 ≤ R → 1 ≤ D → 0 ≤ ε →
          Real.log (D : ℝ) ≤
            C * ((L : ℝ) / (R : ℝ)) ^ 2 *
              (1 + Real.sqrt ε * min ((R : ℝ) ^ 2) (Real.log (D : ℝ))) →
          (ε ≤ c₁ * ((R : ℝ) ^ 4)⁻¹ ∨
           Real.sqrt ε * ((L : ℝ) / (R : ℝ)) ^ 2 ≤ c₁) →
          Real.log (D : ℝ) ≤ 2 * C * ((L : ℝ) / (R : ℝ)) ^ 2) ∧
      (∀ c : ℝ, 0 < c → c ≤ 1 →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (L R D : ℕ) (ε : ℝ),
            1 ≤ R → 1 ≤ D → 0 ≤ ε → ε ≤ ε₀ →
            c * (L : ℝ) ≤ (R : ℝ) →
            Real.log (D : ℝ) ≤
              C * ((L : ℝ) / (R : ℝ)) ^ 2 *
                (1 + Real.sqrt ε * min ((R : ℝ) ^ 2) (Real.log (D : ℝ))) →
            (D : ℝ) ≤ Real.exp (2 * C / c ^ 2)) :=
  thm_1_2_approx_storage_of_pins (@lem_4_8_approx_pin_proof) (@lem_4_9_approx_spectral_proof)
    q ρ J Δ W hq hρ hJ hΔ hW ent hI1 hAFW

end QuantumStorageAreaLaw
