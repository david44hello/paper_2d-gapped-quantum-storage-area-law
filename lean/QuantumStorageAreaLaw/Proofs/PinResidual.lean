-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.PinEnergy
import Mathlib.Tactic.FieldSimp

/-! Perturbation estimates in the original band and on the complementary subspace. -/

public section
namespace QuantumStorageAreaLaw.PinEnergy
open Matrix
open scoped ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} {H P E G : Matrix α α ℂ} {w Δ θ t κ e₀ β : ℝ} {u v : α → ℂ}

theorem rayleigh (hb : HasGappedBand H P 0 w Δ m) (he : IsOrthProj E)
    (ht : 0 ≤ t) (ht' : t ≤ Δ / 4) :
    (∀ x, P *ᵥ x = x → (-t) * vecNormSq x ≤ (vecInner x ((H - (t:ℂ) • E) *ᵥ x)).re ∧
      (vecInner x ((H - (t:ℂ) • E) *ᵥ x)).re ≤ w * vecNormSq x) ∧
    (∀ x, P *ᵥ x = 0 → (w + 3 / 4 * Δ) * vecNormSq x ≤
      (vecInner x ((H - (t:ℂ) • E) *ᵥ x)).re) := by
  constructor
  · intro x hx
    rw [penalized]
    obtain ⟨ha, h⟩ := in_band hb hx
    obtain ⟨hl, hu⟩ := penalty_bounds he x
    constructor <;> linarith only [ha, h, mul_nonneg ht hl, mul_le_mul_of_nonneg_left hu ht]
  · intro x hx
    rw [penalized]
    have hq := (mul_le_mul_of_nonneg_left (penalty_bounds he x).2 ht).trans
      (mul_le_mul_of_nonneg_right ht' (vecNormSq_nonneg x))
    linarith only [off_band hb hx, hq]

theorem orthogonal_lower (hb : HasGappedBand H P 0 w Δ m) (he : IsOrthProj E)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ht' : t ≤ Δ / 4)
    (hp : P *ᵥ v = v) (hθ : 0 ≤ θ) (hc : OpNormLe (P * E * P - ketBra v v) θ)
    (x : α → ℂ) (hx : vecInner v x = 0) :
    (-2*t*θ) * vecNormSq x ≤ (vecInner x ((H - (t:ℂ) • E) *ᵥ x)).re := by
  rw [penalized]
  have hm := mul_le_mul_of_nonneg_left (orthogonal_penalty hb he hp hθ hc x hx) ht
  have hn := mul_nonneg (by linarith : 0 ≤ w + Δ - 2*t) (vecNormSq_nonneg (x - P *ᵥ x))
  linarith only [hm, hn, split_lower hb x]

theorem energy_floor (hb : HasGappedBand H P 0 w Δ m) (he : IsOrthProj E)
    (hw : 0 ≤ w) (hΔ : 0 ≤ Δ) (ht : 0 ≤ t)
    (hg : HasUniqueGroundState (H - (t:ℂ) • E) u e₀ β) :
    -t ≤ e₀ := by
  have h := penalized H E t u
  rw [hg.eig, vecInner_smul_right, vecInner_self, hg.unit, Complex.ofReal_one, mul_one,
    Complex.ofReal_re] at h
  have hh := (mul_nonneg (add_nonneg hw hΔ) (vecNormSq_nonneg _)).trans (split_lower hb u)
  have hu := mul_le_mul_of_nonneg_left ((penalty_bounds he u).2.trans_eq hg.unit) ht
  linarith only [h, hh, hu]

/-- Centering at the lowest eigenvalue only improves the residual compared
to centering at the elementary lower bound -t. -/
theorem center_residual (hg : HasUniqueGroundState G u e₀ β)
    (hβ : 0 ≤ β) (hv : vecNormSq v = 1) (ht : -t ≤ e₀) :
    vecNorm (G *ᵥ v - (e₀:ℂ) • v) ≤ vecNorm (G *ᵥ v + (t:ℂ) • v) := by
  have h := hasUniqueGroundState_quad_ge hg hβ v
  rw [hv, mul_one] at h
  apply le_of_sq_le_sq _ (vecNorm_nonneg _)
  rw [vecNorm_sq, vecNorm_sq, vecNormSq_sub, vecNormSq_add, vecNormSq_smul,
    vecNormSq_smul, hv, vecInner_smul_right, vecInner_smul_right, ← vecInner_conj_symm v]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, zero_mul, sub_zero, mul_one]
  have hpos : 0 ≤ e₀ + t := by linarith
  nlinarith only [sq_nonneg (e₀+t), mul_le_mul_of_nonneg_left h hpos]

theorem residual (hb : HasGappedBand H P 0 w Δ m) (he : IsOrthProj E)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hv : vecNormSq v = 1) (hp : P *ᵥ v = v)
    (hexp : 1 - κ ≤ (vecInner v (E *ᵥ v)).re) :
    vecNorm ((H - (t:ℂ) • E) *ᵥ v + (t:ℂ) • v) ≤ w + t * Real.sqrt κ := by
  have hsq : vecNormSq (v - E *ᵥ v) ≤ κ := by
    rw [vecNormSq_sub, hv, ← isOrthProj_quad_eq_normSq he]
    linarith
  have hn : vecNorm ((t:ℂ) • (v - E *ᵥ v)) ≤ t * Real.sqrt κ := by
    unfold vecNorm
    rw [vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg ht, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq ht]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) ht
  have hh : (H - (t:ℂ) • E) *ᵥ v + (t:ℂ) • v = H *ᵥ v + (t:ℂ) • (v - E *ᵥ v) := by
    rw [sub_mulVec, smul_mulVec, smul_sub]
    abel
  rw [hh]
  exact (vecNorm_add_le _ _).trans (add_le_add (norm_in_band hb hw hp hv) hn)

end QuantumStorageAreaLaw.PinEnergy
