-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.Refine
import QuantumStorageAreaLaw.Proofs.Seams
import QuantumStorageAreaLaw.Proofs.Isoperimetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summation of the refinement costs. For a candidate set A we refine all
remaining bad pieces as a single set U, and bound the excess of the entropy over
a constant times the planar perimeter. In this form the cuts telescope even
when successive grids are translated independently. -/

public section
namespace QuantumStorageAreaLaw.Tiles

@[expose] def Step {L : ℕ} (S : Finset (Site L) → ℝ) (C : ℝ) (p s₀ N : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s₀ ≤ s → 4*p*s+4 < L → ∀ A : Finset (Site L),
    ∃ U : Finset (Site L), U.card ≤ 4*N*s^2 ∧
      S A - C * per A ≤ S U - C * per U + 4*C*(A.card : ℝ)/s

private theorem scale_cost {a t s n : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hn : 0 ≤ n) (ha : a ≤ 4*n*s^2) (hlo : s ≤ 3*t) (hhi : 2*t ≤ s) :
    a/t + 24*n*t ≤ 24*n*s := by
  have hu : a/t ≤ 12*n*s := by
    apply (div_le_iff₀ ht).mpr
    linarith only [ha, mul_le_mul_of_nonneg_left hlo (show 0 ≤ 4*n*s by positivity)]
  linarith only [hu, mul_le_mul_of_nonneg_left hhi hn]

/-- The term proportional to the scale pays for refining all the bad pieces.
The area term pays for the grid chosen at the current scale. -/
theorem iterate {L p s₀ N : ℕ} {S : Finset (Site L) → ℝ} {C B h : ℝ}
    (hc : 0 ≤ C) (hh : 0 ≤ h) (hb : 4*C ≤ B) (hb' : ((s₀:ℝ)+2)*h ≤ B)
    (hv : ∀ A, S A ≤ A.card*h) (step : Step S C p s₀ N)
    (s : ℕ) (hs : 1 ≤ s) (hfit : 4*p*s+4 < L) (A : Finset (Site L)) :
    S A - C * per A ≤ B * (A.card / (s:ℝ) + 24 * N * s) := by
  have hb0 : 0 ≤ B := (by positivity : 0 ≤ 4*C).trans hb
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    have hs' : (0:ℝ) < s := by exact_mod_cast hs
    by_cases hstart : 2 ≤ s ∧ s₀ ≤ s
    · obtain ⟨U, hcard, hu⟩ := step s hs hstart.2 hfit A
      let t := s / 2
      have ht : 1 ≤ t := by omega
      have hlt : t < s := by omega
      have htf : 4*p*t+4 < L := by
        have := Nat.mul_le_mul_left (4*p) hlt.le
        omega
      have hprev := ih t hlt ht htf U
      have hcost : (U.card:ℝ) / t + 24 * N * t ≤ 24 * (N:ℝ) * s := by
        apply scale_cost (by exact_mod_cast ht) hs' (Nat.cast_nonneg _)
        · exact_mod_cast hcard
        · exact_mod_cast (show s ≤ 3*t by omega)
        · exact_mod_cast (show 2*t ≤ s by omega)
      have hgrid : 4*C*(A.card:ℝ)/s ≤ B*(A.card/(s:ℝ)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hb (by positivity)
      linarith only [hu, hprev, mul_le_mul_of_nonneg_left hcost hb0, hgrid]
    · have hsm : (s:ℝ) ≤ (s₀:ℝ) + 2 := by exact_mod_cast (show s ≤ s₀ + 2 by omega)
      have hsB := (mul_le_mul_of_nonneg_right hsm hh).trans hb'
      calc
        S A - C * per A ≤ A.card*h := (sub_le_self _ (by positivity)).trans (hv _)
        _ ≤ B*(A.card / (s:ℝ)) := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ hs').mpr
          linarith only [mul_le_mul_of_nonneg_right hsB (Nat.cast_nonneg (α := ℝ) A.card)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hb0

/-- Choose a starting scale using the smaller of the boundary length
and the maximum chart size. -/
private theorem start_scale {L p a b : ℕ}
    (hL : 4*p+5 ≤ L) (hb : 1 ≤ b) (ha : a ≤ 2*b^2) (ha' : a ≤ L*L) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ b ∧ 4*p*s+4 < L ∧
      a ≤ (2 + 4*(4*p+5)^2)*b*s := by
  let c := 4*p+5
  have hc : 0 < c := by omega
  let s := min b (L / c)
  have hs : 1 ≤ s := le_min hb ((Nat.le_div_iff_mul_le hc).mpr (by simpa using hL))
  have hcs : c*s ≤ L := (Nat.mul_le_mul_left c (min_le_right b _)).trans (Nat.mul_div_le L c)
  have hf : 4*p*s+4 < L := by unfold c at hcs; rw [Nat.add_mul] at hcs; omega
  refine ⟨s, hs, min_le_left _ _, hf, ?_⟩
  rcases le_total b (L/c) with h | h
  · have he : s = b := min_eq_left h
    rw [he]
    exact ha.trans (by nlinarith [Nat.zero_le ((4*p+5)^2 * b^2)])
  · have he : s = L/c := min_eq_right h
    have hu : L < (s+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (by omega)
    have hls : L ≤ 2*c*s := by nlinarith only [hu, Nat.mul_le_mul_left c hs]
    have hlb : L ≤ 2*c*b := by nlinarith only [hls, Nat.mul_le_mul_left (2*c) (show s ≤ b from min_le_left _ _)]
    exact ha'.trans ((Nat.mul_le_mul hlb hls).trans (by unfold c; nlinarith [Nat.zero_le (b*s)]))

/-- A uniform area estimate from the one-step refinement and volume bound. -/
theorem area_of_step (p s₀ N : ℕ) {C h : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ (geom : Geometry) (L : ℕ) (S : Finset (Site L) → ℝ),
    (∀ A, S A ≤ A.card*h) → (∀ A, S A ≤ S Aᶜ) →
    Step S C p s₀ N → ∀ A, S A ≤ K * edgeBoundaryCard geom L A := by
  let B := 4*C + ((s₀:ℝ)+2)*h
  let c := 4*(p:ℝ)+5
  let K := 1 + (c^2 * h + (9*C + B*((2+4*c^2) + 24*N)))
  have hB : 0 ≤ B := by unfold B; positivity
  have hK : 0 < K := by unfold K; positivity
  have hK₁ : c^2*h ≤ K := by
    unfold K
    linarith [show 0 ≤ (9*C + B*((2+4*c^2) + 24*N)) by positivity]
  have hK₂ : 9*C + B*((2+4*c^2) + 24*N) ≤ K := by
    unfold K
    linarith [show 0 ≤ c^2*h by positivity]
  refine ⟨K, hK, ?_⟩
  intro geom L S hv hcomp hstep
  have bound (A : Finset (Site L)) (hhalf : 2*A.card ≤ L*L) :
      S A ≤ K * edgeBoundaryCard geom L A := by
    let b := edgeBoundaryCard geom L A
    have ha : A.card ≤ 2*b^2 := (GridLines.iso geom A hhalf).1
    by_cases hb : 1 ≤ b
    · have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
      by_cases hL : 4*p+5 ≤ L
      · obtain ⟨s, hs, hsb, hfit, hr⟩ := start_scale hL hb ha (show A.card ≤ L*L by omega)
        have ht := iterate hc hh (B := B) (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (by positivity)) hv hstep s hs hfit A
        have hper : (per A:ℝ) ≤ 9*b := by exact_mod_cast per_le_nine_mul_edgeBoundaryCard geom A hhalf
        have hs' : (s:ℝ) ≤ b := by exact_mod_cast hsb
        have hratio : (A.card:ℝ) / s ≤ (2 + 4*c^2)*b := by
          apply (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr
          unfold c
          exact_mod_cast hr
        have hco := mul_le_mul_of_nonneg_left
          (add_le_add hratio (mul_le_mul_of_nonneg_left hs' (by positivity : (0:ℝ) ≤ 24*N))) hB
        change S A ≤ K * (b : ℝ)
        linarith only [ht, hco, mul_le_mul_of_nonneg_left hper hc,
          mul_le_mul_of_nonneg_right hK₂ (Nat.cast_nonneg (α := ℝ) b)]
      · have hL' : (L:ℝ) ≤ c := by unfold c; exact_mod_cast (show L ≤ 4*p+5 by omega)
        have ha' : (A.card:ℝ) ≤ (L:ℝ)^2 := by
          exact_mod_cast (show A.card ≤ L^2 by rw [Nat.pow_two]; omega)
        exact (hv A).trans ((mul_le_mul_of_nonneg_right
          (ha'.trans (pow_le_pow_left₀ (by positivity) hL' 2)) hh).trans
            (hK₁.trans (le_mul_of_one_le_right hK.le hb')))
    · have hb0 : b = 0 := by omega
      have he : A.card = 0 := by simpa [hb0] using ha
      change S A ≤ K * (b:ℝ)
      simpa [he, hb0] using hv A
  intro A
  by_cases hA : 2*A.card ≤ L*L
  · exact bound A hA
  have ht : A.card + Aᶜ.card = L * L := by simp [Site]
  have hw := (hcomp A).trans (bound Aᶜ (by omega))
  rwa [edgeBoundaryCard_compl] at hw

end QuantumStorageAreaLaw.Tiles
