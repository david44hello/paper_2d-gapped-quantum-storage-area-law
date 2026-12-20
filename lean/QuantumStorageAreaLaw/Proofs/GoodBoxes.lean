-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.LocalInput
import QuantumStorageAreaLaw.Proofs.BandCompression
import QuantumStorageAreaLaw.Proofs.Frame
import QuantumStorageAreaLaw.Proofs.Operators
import QuantumStorageAreaLaw.Proofs.PinAssembly
import QuantumStorageAreaLaw.Proofs.Seams
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local entropy bounds on rectangles with almost commuting chart observables. -/

public section
namespace QuantumStorageAreaLaw

open Matrix WithLp

private theorem column_unit {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {P : Matrix α α ℂ} {V : Matrix α (Fin m) ℂ} (hV : RangeIsometry V P) (i : Fin m) :
    vecNormSq (fun x => V x i) = 1 := by
  apply Complex.ofReal_injective
  rw [← Frames.energy, Complex.ofReal_one]
  exact (congrArg (fun M => M i i) hV.iso).trans (Matrix.one_apply_eq i)

private theorem vecNorm_triangle {α : Type*} [Fintype α] (x y z : α → ℂ) :
    vecNorm (x - z) ≤ vecNorm (x - y) + vecNorm (y - z) := by
  simp only [vecNorm, vecNormSq_toLp, Real.sqrt_sq (norm_nonneg _)]
  exact norm_sub_le_norm_sub_add_norm_sub (toLp 2 x) (toLp 2 y) (toLp 2 z)

/-- Choose the pinning strength, off-diagonal tolerance and band width uniformly
over all dimensions up to the prescribed bound. -/
private theorem pinScales {g Δ C_W : ℝ} (hg : 1 ≤ g) (hΔ : 0 < Δ) (hC : 0 < C_W) :
    ∃ τ η w₀ : ℝ, 0 < τ ∧ τ ≤ 1 / 4 ∧ 0 < η ∧ 0 < w₀ ∧ w₀ ≤ Δ / 4 ∧
      ∀ {m w : ℝ}, 1 ≤ m → m ≤ g → 0 ≤ w → w ≤ w₀ →
        let κ := 2 * m ^ 2 * η
        w ≤ τ * Δ / 4 ∧
        κ + 2 * (m * Real.sqrt κ) ≤ 1 / 4 ∧
        4 / 3 * C_W * τ + 2 * Real.sqrt 2 * (w / (τ * Δ) + Real.sqrt κ) ≤
          1 / (4 * Real.sqrt m) := by
  have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg
  let ε := 1 / (64 * g)
  have hε : 0 < ε := by unfold ε; positivity
  have hεg : ε * g = 1 / 64 := by unfold ε; field_simp
  have hε1 : ε ≤ 1 / 64 := hεg ▸ le_mul_of_one_le_right hε.le hg
  let τ := min (1 / 4) (ε / C_W)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 4 := min_le_left _ _
  have ht : 0 < τ * Δ := mul_pos hτ hΔ
  have htr : C_W * τ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  let η := ε ^ 2 / (2 * g ^ 2)
  have hη : 0 < η := by unfold η; positivity
  have hw₀ : ε * (τ * Δ) ≤ τ * Δ / 4 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε1]) ht.le
  refine ⟨τ, η, ε * (τ * Δ), hτ, hτ1, hη, mul_pos hε ht,
    hw₀.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hΔ.le (by linarith only [hτ1])) (by norm_num)), ?_⟩
  intro m w hm hmg hw hw'
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  let κ := 2 * m ^ 2 * η
  have hk : κ ≤ ε ^ 2 := by
    calc
      κ ≤ 2 * g ^ 2 * η := by unfold κ; gcongr
      _ = ε ^ 2 := by unfold η; field_simp
  have hs : Real.sqrt κ ≤ ε := (Real.sqrt_le_iff).mpr ⟨hε.le, hk⟩
  have hθ : m * Real.sqrt κ ≤ 1 / 64 := by
    rw [← hεg, mul_comm ε]
    gcongr
  refine ⟨hw'.trans hw₀, ?_, ?_⟩
  · change κ + 2 * (m * Real.sqrt κ) ≤ 1 / 4
    nlinarith only [hk, hθ, hε, hε1]
  · have hratio := (div_le_iff₀ ht).mpr hw'
    have htwo : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmg' : Real.sqrt m ≤ g :=
      Real.sqrt_le_iff.mpr ⟨hg0.le, hmg.trans (by nlinarith only [hg])⟩
    calc
      _ ≤ 4 / 3 * ε + 2 * 2 * (ε + ε) := by
        rw [mul_assoc (4 / 3 : ℝ)]
        gcongr
      _ ≤ 16 * ε := by linarith only [hε]
      _ ≤ 1 / (4 * Real.sqrt m) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          _ ≤ 16 * ε * (4 * g) := by gcongr
          _ = 1 := by linarith only [hεg]

/-- A nonempty subset of a chart box cannot cover the whole torus. -/
private theorem boxBoundary {geom : Geometry} {L s c : ℕ} {A B : Finset (Site L)}
    (hc : 1000 ≤ c) (hL : 4 * c * s + 4 < L) (hB : B.card ≤ 4 * s ^ 2)
    (hA : A.Nonempty) (hAB : A ⊆ B) : (1 : ℝ) ≤ ambBoundaryCard geom L A := by
  have hs : 2 * s < L := by
    have := Nat.mul_le_mul_right s (show 2 ≤ 4 * c by omega)
    omega
  have hcard : A.card < L * L := calc
    A.card ≤ 4 * s ^ 2 := (Finset.card_le_card hAB).trans hB
    _ = (2 * s) * (2 * s) := by ring
    _ < L * L := by gcongr
  exact_mod_cast Tiles.one_le_ambBoundaryCard geom A hA (fun _ => hcard)

/-- Absorb the transport error and the cost of mixing into the boundary coefficient. -/
private theorem frameArea {m g b C₃ C_loc M : ℝ}
    (hm : 1 ≤ m) (hmg : m ≤ g) (hb : 1 ≤ b) (h₃ : 0 ≤ C₃) (hloc : 0 ≤ C_loc)
    (hM : M ≤ C₃ + C_loc * b) :
    2 * m * (Real.log m + M) ≤ 2 * g * (Real.log g + C₃ + C_loc) * b := by
  have hm0 := lt_of_lt_of_le zero_lt_one hm
  have hlog := Real.log_nonneg (hm.trans hmg)
  have hcost := le_mul_of_one_le_right (add_nonneg hlog h₃) hb
  calc
    _ ≤ 2 * m * ((Real.log g + C₃ + C_loc) * b) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul]
      linarith only [Real.log_le_log hm0 hmg, hM, hcost]
    _ ≤ 2 * g * (Real.log g + C₃ + C_loc) * b := by
      rw [mul_assoc (2 * g)]
      gcongr

/-- A commuting approximation on the chart gives a uniform local area bound
for every unit vector in the band. -/
theorem goodSquares (pins : ExteriorPinLemma) (spec : PinnedSpectrumLemma)
    {q ρ g : ℕ} {J Δ : ℝ} {ent : QuantumEntropyLaws q}
    (ana : AllStatesAnalyticInput q ρ J Δ g ent) (hg : 1 ≤ g) (hΔ : 0 < Δ) :
    ∃ τ δ w₀ C : ℝ, 0 < τ ∧ τ ≤ 1 / 4 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < w₀ ∧
      w₀ ≤ Δ / 4 ∧ 0 ≤ C ∧ GoodSquares ana τ δ w₀ C := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨τ, η, w₀, hτ, hτ1, hη, hw₀, hw₀Δ, hscales⟩ :=
    pinScales hg' hΔ ana.C_W_pos
  obtain ⟨δ, hδ, hδ1, hdiag⟩ := exists_offDiagonal_of_isDeltaCommuting η hη hg
  let C := 2 * (g : ℝ) * (Real.log g + ana.C₃ + ana.C_loc τ)
  have hloc := ana.C_loc_nonneg τ hτ hτ1
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (Real.log_nonneg hg') ana.C₃_nonneg) hloc)
  refine ⟨τ, δ, w₀, C, hτ, hτ1, hδ, hδ1, hw₀, hw₀Δ, hC, ?_⟩
  intro geom L m s E₀ w H P V Ω B Z center _hL hm hmg hw hw' hband hV hΩ hPΩ
    hs hchart hrect hcard hcenter hball hdist hcomm A hAB
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hu : vecNormSq (fun p : Config (Site L) q × Fin 1 => Ω p.1) = 1 := by
      simpa only [vecNormSq, Fintype.sum_prod_type, Fin.sum_univ_one] using hΩ
    rw [ent.empty _ hu]
    exact mul_nonneg hC (Nat.cast_nonneg _)
  have hb := boxBoundary (geom := geom) (ana.cPatch_ge τ hτ hτ1) hchart hcard hA hAB
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmg' : (m : ℝ) ≤ g := by exact_mod_cast hmg
  obtain ⟨hwidth, hsmall, hclose⟩ := hscales hm' hmg' hw hw'
  obtain ⟨V', hV', hoff⟩ := hdiag hmg P V Z hV hcomm
  -- Pin each column and transport the resulting ground state back to the band.
  have hvec (i : Fin m) : ∃ x : Config (Site L) q → ℂ,
      vecNormSq x = 1 ∧ P.mulVec x = x ∧
      vecNorm (x - fun a => V' a i) ≤ 1 / (4 * Real.sqrt m) ∧
      ent.S (fun p : Config (Site L) q × Fin 1 => x p.1) (A, false) ≤
        ana.C₃ + ana.C_loc τ * (ambBoundaryCard geom L A : ℝ) := by
    obtain ⟨E, hE, hexp, _, hcomp⟩ := pins.2 hm P V' Z η hη.le hV' hoff i
    let κ := 2 * (m : ℝ) ^ 2 * η
    obtain ⟨u, e, hgs, hnear⟩ :=
      (spec hm _ P (embedComplOp Z E) (fun a => V' a i) w Δ τ κ (m * Real.sqrt κ)
        hband.shift (embedComplOp_isOrthProj Z hE) (column_unit hV' i) (Frames.isoCol hV' i)
        hΔ hτ hτ1 (by unfold κ; positivity) (by positivity) hsmall hw hwidth hexp hcomp).1
    rw [Complex.ofReal_mul, sub_right_comm] at hgs
    have hu := hgs.unshift
    obtain ⟨x, hx, hPx, hxu, hS⟩ :=
      ana.transport H P Z B E u _ hband hτ hτ1 hw hwidth hE hdist hcard hu
    have hlocal := ana.local_area H B Z center E u hτ hτ1 hs (fun _ => hchart)
      hrect hcenter hball hE hu A hAB
    refine ⟨x, hx, hPx, (vecNorm_triangle x u _).trans ((add_le_add hxu hnear).trans hclose), ?_⟩
    exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) (hS A hAB))).trans
      (add_le_add_right hlocal _)
  choose x hunit hin hnear hS using hvec
  obtain ⟨M, _, ⟨i, rfl⟩, hframe⟩ :=
    (lem_5_8_frame_proof hm ent P V' x hV' hunit hin hnear).2 Ω A hΩ hPΩ
  exact hframe.trans (frameArea hm' hmg' hb ana.C₃_nonneg hloc (hS i))

end QuantumStorageAreaLaw
