-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy
import QuantumStorageAreaLaw.Proofs.AllStates
import QuantumStorageAreaLaw.Proofs.ExteriorPins
import QuantumStorageAreaLaw.Proofs.PinnedSpectrum

public section
namespace QuantumStorageAreaLaw
open Matrix

/-- Area bound for all band vectors, using the stated analytic and entropy laws.
The exterior projections and the pinned spectral estimate are proved internally. -/
theorem thm_1_3_all_states_area_proof
    (q ρ g : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hg : 1 ≤ g) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hAna : AllStatesAnalyticInput q ρ J Δ g ent) :
    ∃ (C w₀ : ℝ), 0 < C ∧ 0 < w₀ ∧
      ∀ (geom : Geometry) (L m : ℕ) (E₀ w : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin m) ℂ)
        (Ω : Config (Site L) q → ℂ) (A : Finset (Site L)),
        1 ≤ L → 1 ≤ m → m ≤ g →
        0 ≤ w → w ≤ w₀ →
        HasGappedBand H.toMatrix P E₀ w Δ m →
        RangeIsometry V P →
        vecNormSq Ω = 1 →
        P.mulVec Ω = Ω →
        ent.S (fun p : Config (Site L) q × Fin 1 => Ω p.1) (A, false) ≤
          C * (edgeBoundaryCard geom L A : ℝ) := by
  exact thm_1_3_all_states_area_of_pins lem_5_5_pins_all_proof
    (@lem_5_6_pinned_spectrum_proof) q ρ g J Δ hq hρ hg hJ hΔ ent hAna

end QuantumStorageAreaLaw
