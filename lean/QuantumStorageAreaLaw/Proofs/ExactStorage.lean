-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.PinAssembly
public import QuantumStorageAreaLaw.Proofs.Operators
public import QuantumStorageAreaLaw.Defs.Entropy
import QuantumStorageAreaLaw.Proofs.Checkerboard
import QuantumStorageAreaLaw.Proofs.Storage

public section
namespace QuantumStorageAreaLaw
open Matrix

/-- Enlarge only the recorded strength bound, preserving every local term. -/
@[expose] def AdmissibleHam.raiseStrength {geom : Geometry} {L q ρ : ℕ} {J : ℝ}
    (H : AdmissibleHam geom L q ρ J) (K : ℝ) : AdmissibleHam geom L q ρ (max J K) where
  terms := H.terms
  termOp := H.termOp
  nonempty := H.nonempty
  diam_le := H.diam_le
  hermitian := H.hermitian
  norm_le := fun X hX => opNormLe_iff.mpr
    ((opNormLe_iff.mp (H.norm_le X hX)).trans (le_max_left _ _))

/-- Exact storage from the exterior projection lemma and angular decoupling. -/
theorem thm_1_1_exact_storage_of_pin (pin : ExactPinLemma)
    (q ρ : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (_hρ : 1 ≤ ρ) (_hJ : 0 < J) (hΔ : 0 < Δ)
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
        Real.log (D : ℝ) ≤ C * ((L : ℝ) / (R : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hall⟩ := Board.storage hI1 hq 0 le_rfl lem_4_4_checkerboard_separation_proof
  refine ⟨C, hC, ?_⟩
  intro geom L R D E₀ H P V hR hRL hD hband hV hcorr
  rw [← mul_one (C * _)]
  refine hall geom L R D (H.raiseStrength Δ) P V 1 hR hRL hD hV le_rfl ?_
  intro Q hQ
  obtain ⟨K, hk, hn, e, hg⟩ := exact_pin_assembly pin (by omega) hD _ P V Q hband hV hΔ (hcorr Q hQ)
  exact ⟨K, purifiedState V, e, hk, hn, hg, fun _ _ _ _ => by simp⟩

end QuantumStorageAreaLaw
