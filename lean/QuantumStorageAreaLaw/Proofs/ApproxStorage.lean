-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.ExactStorage
import QuantumStorageAreaLaw.Proofs.Checkerboard
import QuantumStorageAreaLaw.Proofs.Storage
import QuantumStorageAreaLaw.Proofs.Purification
import QuantumStorageAreaLaw.Proofs.Transfer
import QuantumStorageAreaLaw.Proofs.Consequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximate storage, absorption of the error, and macroscopic degeneracy. -/

public section
namespace QuantumStorageAreaLaw
open Matrix GeometricStorage

private theorem transferCost {a b ε u r z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hr : 0 ≤ r) (hu : u ≤ r) :
    4 * (a * Real.sqrt ε) * min (u * b) z + 4 * Real.log 2 ≤
      (4 * Real.log 2 + 4 * a * (1 + b)) * (1 + Real.sqrt ε * min r z) := by
  have hmin : min (u * b) z ≤ (1 + b) * min r z := by
    rcases le_total r z with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hu hb])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by nlinarith)
  have hlog := Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 4 * (a * Real.sqrt ε) by positivity)
  have h₂ : 0 ≤ 4 * Real.log 2 * (Real.sqrt ε * min r z) := by positivity
  have h₃ : 0 ≤ 4 * a * (1 + b) := by positivity
  linarith only [h₁, h₂, h₃]

private theorem uniformAbsorption {C : ℝ} (hC : 0 < C) {L R D : ℕ} {ε : ℝ}
    (hR : 1 ≤ R) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (h : Real.log (D : ℝ) ≤ C * ((L:ℝ) / R)^2 *
      (1 + Real.sqrt ε * min ((R:ℝ)^2) (Real.log D)))
    (hs : ε ≤ min 1 (1 / 2 / C) * ((R:ℝ)^4)⁻¹ ∨
      Real.sqrt ε * ((L:ℝ) / R)^2 ≤ min 1 (1 / 2 / C)) :
    Real.log D ≤ 2 * C * ((L:ℝ) / R)^2 := by
  refine absorbError (Real.log_nonneg (by exact_mod_cast hD)) hC.le (sq_nonneg _) h ?_
  rcases hs with hs | hs
  · left
    apply inverseFourth hε (Nat.cast_pos.mpr hR)
    rw [one_div]
    exact hs.trans (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
  · right
    rw [mul_assoc, mul_comm C]
    exact (le_div_iff₀ hC).mp (hs.trans (min_le_right _ _))

theorem thm_1_2_approx_storage_of_pins
    (decoder : DecoderPinLemma) (spectral : SpectralPinLemma)
    (q ρ : ℕ) (J Δ W : ℝ)
    (hq : 2 ≤ q) (_hρ : 1 ≤ ρ) (_hJ : 0 < J) (hΔ : 0 < Δ) (hW : 0 ≤ W)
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
            (D : ℝ) ≤ Real.exp (2 * C / c ^ 2)) := by
  let a := 4 * (W + Δ) / Δ
  let b := Real.log (q:ℝ)
  let cost := 4 * Real.log 2 + 4 * a * (1 + b)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hlog := Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ))
  have he : 0 ≤ cost := by unfold cost; positivity
  obtain ⟨C, hC, hall⟩ := Board.storage hI1 hq cost he lem_4_4_checkerboard_separation_proof
  let εStar := (Δ / 8 / (W + Δ))^2
  refine ⟨C, εStar, hC, by unfold εStar; positivity, ?_,
    ⟨min 1 (1 / 2 / C), by positivity, fun _ _ _ _ => uniformAbsorption hC⟩, ?_⟩
  · intro geom L R D E₀ w ε H P V hR hRL hD hw hwW hε hε' hband hV hdec
    have hsmall : (W + Δ) * Real.sqrt ε ≤ Δ / 8 := by
      rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < W + Δ)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hε'⟩
    let δ := 4 * (W + Δ) * Real.sqrt ε / Δ
    have hd0 : 0 ≤ δ := by unfold δ; positivity
    have hd1 : δ ≤ 1 := by
      unfold δ
      apply (div_le_iff₀ hΔ).mpr
      linarith
    have hd : δ = a * Real.sqrt ε := by unfold δ a; ring
    have hz : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    refine hall geom L R D (H.raiseStrength (W + Δ)) P V _ hR hRL hD hV
      (le_add_of_nonneg_right (by positivity)) ?_
    intro Q hQ
    obtain ⟨K, hk, hn, u, e, hg, hdist⟩ :=
      approx_pin_assembly decoder spectral (by omega) hD _ P V Q hband hV hΔ hw hwW hε
        hsmall (hdec Q hQ)
    refine ⟨K, u, e, hk, hn, hg, ?_⟩
    intro X U hdis hsize
    have ht := lem_4_10_cmi_transfer_proof hq hD ent hAFW u (purifiedState V) X U δ hdis hg.unit
      (purifiedState_unit hD hV) hd0 hd1 hdist
    rw [hd] at ht
    have ht' := transferCost (ε := ε) (r := (R:ℝ)^2) (u := (X.card:ℝ))
      ha hb hz (sq_nonneg _) (by exact_mod_cast hsize)
    unfold cost b
    unfold b at ht'
    linarith only [ht', (abs_le.mp ht).1]
  · intro c hc _
    refine ⟨((1 / 2 / C) * c ^ 2) ^ 2, by positivity, ?_⟩
    intro L R D ε hR hD _ hε hscale hbound
    have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
    have hratio := macroRatio (Nat.cast_nonneg L) hr hc hscale
    have hsqrt := Real.sqrt_le_iff.mpr ⟨by positivity, hε⟩
    have hs : C * Real.sqrt ε * ((L:ℝ) / R)^2 ≤ 1 / 2 := by
      calc
        _ ≤ C * ((1 / 2 / C) * c ^ 2) * (1 / c ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le) hratio (sq_nonneg _) (by positivity)
        _ = _ := by field_simp
    exact degeneracyBound (Nat.cast_pos.mpr hD) (Nat.cast_nonneg L) hr hc hscale (by positivity)
      (absorbError (Real.log_nonneg (by exact_mod_cast hD)) hC.le (sq_nonneg _) hbound (.inr hs))

end QuantumStorageAreaLaw
