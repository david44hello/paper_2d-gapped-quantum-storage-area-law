-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.PinResidual
import QuantumStorageAreaLaw.Proofs.PhaseAlignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section
namespace QuantumStorageAreaLaw
open Matrix PinEnergy
open scoped ComplexOrder

/-- Spectral pinning with a normalized choice of phase and uniform Rayleigh
bounds on the original band and its orthogonal complement. -/
theorem lem_5_6_pinned_spectrum_proof
    {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (_hm : 1 ≤ m) (H P E_i : Matrix α α ℂ) (v_i : α → ℂ)
    (w Δ τ₀ κ θ : ℝ)
    (hBand : HasGappedBand H P 0 w Δ m)
    (hE_proj : IsOrthProj E_i)
    (hv_unit : vecNormSq v_i = 1)
    (hv_in : P.mulVec v_i = v_i)
    (hΔ : 0 < Δ) (hτ0 : 0 < τ₀) (hτ1 : τ₀ ≤ 1 / 4)
    (_hκ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hSmall : κ + 2 * θ ≤ 1 / 4)
    (hw0 : 0 ≤ w) (hw : w ≤ (τ₀ * Δ) / 4)
    (hExp : 1 - κ ≤ (vecInner v_i (E_i.mulVec v_i)).re)
    (hComp : OpNormLe (P * E_i * P - ketBra v_i v_i) θ) :
    let t := τ₀ * Δ
    (∃ (u_i : α → ℂ) (lam0 : ℝ),
      HasUniqueGroundState (H - (t : ℂ) • E_i) u_i lam0 (t / 2) ∧
      vecNorm (u_i - v_i) ≤ 2 * Real.sqrt 2 * (w / t + Real.sqrt κ)) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ t →
      let Hlam := H - (lam : ℂ) • E_i
      (∀ x : α → ℂ, P.mulVec x = x →
        (-lam) * vecNormSq x ≤ (vecInner x (Hlam.mulVec x)).re ∧
        (vecInner x (Hlam.mulVec x)).re ≤ w * vecNormSq x) ∧
      (∀ x : α → ℂ, P.mulVec x = 0 →
        (w + (3 / 4 : ℝ) * Δ) * vecNormSq x ≤ (vecInner x (Hlam.mulVec x)).re)) := by
  let t := τ₀ * Δ
  have ht : 0 < t := mul_pos hτ0 hΔ
  have ht' : t ≤ Δ / 4 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hτ1 hΔ.le]
  refine ⟨?_, fun lam hlo hhi => rayleigh hBand hE_proj hlo (hhi.trans ht')⟩
  let G := H - (t : ℂ) • E_i
  let μ := w - t * (1 - κ)
  let β := -2 * t * θ
  have hG : G.IsHermitian := hBand.h_herm.sub (hE_proj.1.smul (by simp [IsSelfAdjoint]))
  have hv : (vecInner v_i (G *ᵥ v_i)).re ≤ μ := by
    unfold G μ
    rw [penalized]
    have hu := (in_band hBand hv_in).2
    rw [hv_unit, mul_one] at hu
    exact sub_le_sub hu (mul_le_mul_of_nonneg_left hExp ht.le)
  have hsep : t/2 ≤ β-μ := by
    unfold β μ
    change w ≤ t/4 at hw
    linarith only [hw, mul_le_mul_of_nonneg_left hSmall ht.le]
  obtain ⟨u, e, hg, he, herr, _⟩ := hermitian_ground_state_of_gap hG v_i hv_unit μ β hv
    (orthogonal_lower hBand hE_proj hw0 ht.le ht' hv_in hθ hComp) (by linarith)
  have hgap : t / 2 ≤ β - e := by linarith
  have hfloor : -t ≤ e := energy_floor hBand hE_proj hw0 hΔ.le ht.le hg
  have hnorm := (center_residual hg (by linarith : 0 ≤ β - e) hv_unit hfloor).trans
    (residual hBand hE_proj hw0 ht.le hv_unit hv_in hExp)
  have hdist : pureTraceDist u v_i ≤ 2 * (w / t + Real.sqrt κ) := by
    have hnonneg : 0 ≤ pureTraceDist u v_i := Real.sqrt_nonneg _
    apply le_of_mul_le_mul_left _ (half_pos ht)
    refine ((mul_le_mul_of_nonneg_right hgap hnonneg).trans herr).trans (hnorm.trans_eq ?_)
    field_simp
  obtain ⟨u', hg', hclose⟩ := phaseAlignment hg hv_unit (half_pos ht).le hgap
  refine ⟨u', e, hg', hclose.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg 2)).trans_eq (by ring)

end QuantumStorageAreaLaw
