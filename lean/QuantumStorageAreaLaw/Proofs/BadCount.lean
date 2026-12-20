-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy
import QuantumStorageAreaLaw.Proofs.BandCompression
import QuantumStorageAreaLaw.Proofs.Operators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.EquivFin

/-! Uniform packing bounds for bad regions separated within each color class. -/

public section
namespace QuantumStorageAreaLaw

open Filter
open scoped Topology

/-- At distance `s`, exponential decay in `√s` absorbs the quadratic bound on region size. -/
private theorem crossCommScale (p : ℕ) {C c δ : ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 < δ) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ a : ℝ, a ≤ ((4 * p * s + 1) ^ 2 : ℕ) →
      C * a * Real.exp (-c * Real.sqrt s) ≤ δ / 4 := by
  have hlim : Tendsto (fun s : ℕ => (s : ℝ) ^ 2 * Real.exp (-c * Real.sqrt s))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * 2 : ℕ) : ℝ) c hc).comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := hlim.const_mul (C * ((4 * p + 1 : ℕ) : ℝ) ^ 2)
  rw [mul_zero] at h
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1, h.eventually_le_const (show 0 < δ / 4 by positivity)]
    with s hs hsmall
  intro a ha
  have hsize : 4 * p * s + 1 ≤ (4 * p + 1) * s := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left hs _
  calc
    C * a * Real.exp (-c * Real.sqrt s)
        ≤ C * (((4 * p + 1) * s) ^ 2 : ℕ) * Real.exp (-c * Real.sqrt s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha.trans (Nat.cast_le.mpr (Nat.pow_le_pow_left hsize 2))) hC.le)
        (Real.exp_pos _).le
    _ ≤ δ / 4 := by simpa only [Nat.cast_pow, Nat.cast_mul, mul_pow, mul_assoc] using hsmall

/-- The number of bad regions is bounded independently of the lattice and scale once regions
of the same color are sufficiently far apart. -/
theorem badCount {q ρ g : ℕ} {J Δ : ℝ} {ent : QuantumEntropyLaws q}
    (ana : AllStatesAnalyticInput q ρ J Δ g ent) (p k : ℕ) (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ s₀ N : ℕ, ∀ {geom : Geometry} {L m s : ℕ} {E₀ w : ℝ}
      (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
      (V : Matrix (Config (Site L) q) (Fin m) ℂ),
      m ≤ g → 0 ≤ w → w ≤ Δ / 4 → HasGappedBand H.toMatrix P E₀ w Δ m →
      RangeIsometry V P → s₀ ≤ s →
      ∀ {ι : Type} (I : Finset ι) (Z : ι → Finset (Site L)) (color : ι → Fin k),
        (∀ i ∈ I, (Z i).card ≤ (4 * p * s + 1) ^ 2) →
        (∀ i ∈ I, IsDeltaBad P (Z i) δ) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → color i = color j →
          SetsDistL1Ge geom L (Z i) (Z j) s) →
        I.card ≤ N := by
  obtain ⟨s₀, hscale⟩ := crossCommScale p ana.C₁_pos ana.c₁_pos hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 16 / δ) ^ (2 * g ^ 2))
  refine ⟨s₀, n * k, ?_⟩
  intro geom L m s E₀ w H P V hm hw hw' hband hV hs ι I Z color hsize hbad hsep
  refine (Finset.card_le_mul_card_image_of_maps_to
    (fun i (_ : i ∈ I) => Finset.mem_univ (color i)) n ?_).trans ?_
  · intro b _
    let F := I.filter fun i => color i = b
    let e := F.equivFin.symm
    have he (i : Fin F.card) : (e i).val ∈ I ∧ color (e i).val = b :=
      Finset.mem_filter.mp (e i).property
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans (isDeltaBad_packing hm δ hd hd1 P V hV
      (fun i : Fin F.card => Z (e i).val) (fun i => hbad _ (he i).1) ?_) hn.le
    intro i j hij O O' ho hnorm ho' hnorm'
    have hdist := hsep _ (he i).1 _ (he j).1
      (fun h => hij (e.injective (Subtype.ext h))) ((he i).2.trans (he j).2.symm)
    have hcross := ana.cross_comm H P _ _ s O O' hband hw hw' hdist ho hnorm ho' hnorm'
    refine opNormLe_iff.mpr ((opNormLe_iff.mp hcross).trans (hscale s hs _ ?_))
    exact_mod_cast min_le_of_left_le (hsize _ (he i).1)
  · simp

end QuantumStorageAreaLaw
