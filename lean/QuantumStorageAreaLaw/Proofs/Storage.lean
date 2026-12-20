-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy
import QuantumStorageAreaLaw.Proofs.Board
import QuantumStorageAreaLaw.Proofs.StorageGeometry
import QuantumStorageAreaLaw.Proofs.Purification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform constants for the exact and approximate storage estimates. -/

public section
namespace QuantumStorageAreaLaw
namespace Board

open Matrix
open scoped Kronecker

theorem chooseScale {c p R lmin : ℕ}
    (hc : c = 8 * p) (hp : 1000 ≤ p) (hmin : 2 ≤ lmin) (hr : c * lmin ≤ R) :
    ∃ l, lmin ≤ l ∧ 102 * l ≤ R ∧ 2 * p * l + 4 < R ∧ R ≤ 2 * c * l := by
  have hc' : 0 < c := by omega
  let l := R / c
  have hl : lmin ≤ l := (Nat.le_div_iff_mul_le hc').mpr ((Nat.mul_comm ..).trans_le hr)
  have h₀ : c * l ≤ R := Nat.mul_div_le R c
  have h₁ : R < c * (l + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hc').mp (Nat.lt_succ_self _)
  refine ⟨l, hl, (Nat.mul_le_mul_right l (show 102 ≤ c by omega)).trans h₀, ?_, ?_⟩
  · have : 2 * p * l + 4 < c * l := by
      rw [hc]
      have hl' : 2 ≤ l := hmin.trans hl
      nlinarith
    exact this.trans_le h₀
  · rw [Nat.mul_right_comm]
    rw [Nat.mul_add, Nat.mul_one] at h₁
    have := Nat.mul_le_mul_left c (hmin.trans hl)
    nlinarith

private theorem largeEstimate {L R l c n t s : ℕ} {z cost logq info : ℝ}
    (hl : 0 < l) (hr : 0 < R) (hscale : R ≤ 2 * c * l)
    (hn : (n : ℝ) ≤ 4 * ((L : ℝ) / l) ^ 2)
    (ht : t ≤ 4 * n * (2 * s + 1)^2)
    (hz : 1 ≤ z) (hcost : 0 ≤ cost) (hq : 0 ≤ logq)
    (hi : 2 * info ≤ n * (cost * z) + 2 * t * logq) :
    info ≤ (4 * (2 * (c : ℝ))^2 * (cost + 8 * (2 * (s : ℝ) + 1)^2 * logq)) *
      ((L : ℝ) / R)^2 * z := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hscale' : (R:ℝ) ≤ 2 * c * l := by exact_mod_cast hscale
  have hratio : (L : ℝ) / l ≤ 2 * c * (L / (R:ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hl' hr']
    linarith only [mul_le_mul_of_nonneg_left hscale' (Nat.cast_nonneg (α := ℝ) L)]
  have hnum := hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hratio 2) (by norm_num))
  have ht' : (t:ℝ) ≤ 4 * n * (2 * (s:ℝ) + 1)^2 := by exact_mod_cast ht
  have htip := mul_le_mul_of_nonneg_right ht' hq
  have htZ := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 4 * (n:ℝ) * (2 * (s:ℝ) + 1)^2 * logq by positivity)
  have hz' : 0 ≤ z := by linarith
  have rhs := mul_le_mul_of_nonneg_right hnum
    (show 0 ≤ (cost + 8 * (2 * (s:ℝ) + 1)^2 * logq) * z by positivity)
  have hp : 0 ≤ (n:ℝ) * (cost * z) + 2 * t * logq := by positivity
  linarith only [hi, htip, htZ, rhs, hp]

/-- Once each square supplies an exterior pin and a transfer budget on one
cell, the cost is uniform in the lattice, band dimension and error. -/
theorem storage {q ρ : ℕ} {J γ κ : ℝ} {ent : QuantumEntropyLaws q}
    (ang : AngularDecouplingInput q ρ J γ κ ent) (hq : 2 ≤ q)
    (extra : ℝ) (he : 0 ≤ extra)
    (cover : ∀ (geom : Geometry) (L l s : ℕ), 2 ≤ l → 1 ≤ s → s < l → 102 * l ≤ L →
      ∃ P : IntervalPartition geom L l,
        ((P.k * P.k : ℕ) : ℝ) ≤ 4 * ((L : ℝ) / l) ^ 2 ∧
        (P.cornerBuffer s).card ≤ 4 * (P.k * P.k) * (2 * s + 1) ^ 2 ∧
        ∀ a b a' b' : Fin P.k, cellIsBlack a b = cellIsBlack a' b' →
          (a,b) ≠ (a',b') → ∀ x ∈ P.cell a b, x ∉ P.cornerBuffer s →
          ∀ y ∈ P.cell a' b', max s (P.cellCornerDist a b x) ≤ distInf geom L x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (geom : Geometry) (L R D : ℕ)
      (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
      (V : Matrix (Config (Site L) q) (Fin D) ℂ) (z : ℝ),
      1 ≤ R → R ≤ L → 1 ≤ D → RangeIsometry V P → 1 ≤ z →
      (∀ Q : Finset (Site L), IsSquare geom L R Q →
        ∃ (K : Matrix (Config {u : Site L // u ∉ Q} q × Fin D)
                      (Config {u : Site L // u ∉ Q} q × Fin D) ℂ)
          (ω : Config (Site L) q × Fin D → ℂ) (e : ℝ),
          K.IsHermitian ∧ OpNormLe K κ ∧
          HasUniqueGroundState (H.toMatrix ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) +
            embedExtOp Q K) ω e γ ∧
          ∀ X U : Finset (Site L), Disjoint X U → X.card ≤ R^2 →
            condMutualInfo (ent.S (purifiedState V)) (X,false) (∅,true) (U,false) ≤
              condMutualInfo (ent.S ω) (X,false) (∅,true) (U,false) + extra * z) →
      Real.log (D:ℝ) ≤ C * ((L:ℝ) / R)^2 * z := by
  let c := 8 * ang.cPatch
  let R₀ := c * ang.lStar
  let cost := ang.cAng + extra
  let F := 4 * (2 * (c:ℝ))^2 * (cost + 8 * (2 * (ang.sStar:ℝ) + 1)^2 * Real.log q)
  have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hcost : 0 ≤ cost := add_nonneg ang.cAng_nonneg he
  let C := 1 + max F ((R₀:ℝ)^2 * Real.log q)
  have hpos : 0 < C := by unfold C; positivity
  refine ⟨C, hpos, ?_⟩
  intro geom L R D H P V z hR hRL hD hIso hz pins
  have hz' : 0 ≤ z := by linarith
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rcases le_or_gt R₀ R with hbig | hsmall
  · have h₁ := ang.sStar_pos
    have h₂ := ang.lStar_gt
    obtain ⟨l, hl, hfit, hchart, hscale⟩ :=
      chooseScale (c := c) rfl ang.cPatch_ge (show 2 ≤ ang.lStar by omega) hbig
    have hl' : 2 ≤ l := by omega
    obtain ⟨part, hn, ht, sep⟩ := cover geom L l ang.sStar hl' h₁ (by omega) (hfit.trans hRL)
    have hψ := purifiedState_unit hD hIso
    have hu := twoColors ent hψ part h₁ (cost * z) part.exists_mem_cell sep (by
      intro a b X U hx hd hsep
      obtain ⟨center, hc, Q, hs, hsub⟩ := part.exists_cell_center_square hl' hRL hchart a b
      obtain ⟨K, ω, e, hk, hnorm, hg, hmove⟩ := pins Q hs
      have hcard : X.card ≤ R^2 := by
        refine (Finset.card_le_card hx).trans ((part.cell_card_le a b).trans ?_)
        have : 2*l ≤ R := by omega
        nlinarith only [Nat.pow_le_pow_left this 2]
      have hang := oneCell ang H part a b Q K e X U center hl (fun _ => hchart.trans_le hRL)
        hsub hc hx hd hk hnorm hg hsep (part.cellCornerDist_le a b)
      refine (hmove X U hd hcard).trans ?_
      unfold cost
      linarith only [hang, mul_le_mul_of_nonneg_left hz ang.cAng_nonneg])
    rw [ent.ref_max_mixed hD V P hIso] at hu
    have hb : Real.log (D:ℝ) ≤ F * ((L:ℝ) / R)^2 * z :=
      largeEstimate (by omega) hR hscale hn ht hz hcost hlog hu
    have hfc : F ≤ C := le_trans (le_max_left _ _) (le_add_of_nonneg_left zero_le_one)
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfc (sq_nonneg _)) hz')
  · have hr0 : (R:ℝ) ≤ R₀ := by exact_mod_cast hsmall.le
    have hc : (R:ℝ)^2 * Real.log q ≤ C :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr0 2) hlog).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))
    calc
      Real.log (D:ℝ) ≤ (L:ℝ)^2 * Real.log q := logD_volume hD hIso ent
      _ = (R:ℝ)^2 * Real.log q * ((L:ℝ) / R)^2 := by field_simp
      _ ≤ C * ((L:ℝ) / R)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hz

end Board
end QuantumStorageAreaLaw
