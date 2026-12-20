-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.LocalInput
import QuantumStorageAreaLaw.Proofs.GoodBoxes
import QuantumStorageAreaLaw.Proofs.AreaBound
import QuantumStorageAreaLaw.Proofs.BadCount
import QuantumStorageAreaLaw.Proofs.EntropyChain
import QuantumStorageAreaLaw.Proofs.Frame
import QuantumStorageAreaLaw.Proofs.Seams
import QuantumStorageAreaLaw.Proofs.TileGeometry
import QuantumStorageAreaLaw.Proofs.Refine
import Mathlib.Tactic.Linarith

/-! From good-box estimates and packing to a uniform area bound for every band vector. -/

public section
namespace QuantumStorageAreaLaw

open Matrix Finset Tiles

/-- A pure physical state is its own purification with a one-dimensional reference.
This gives zero entropy on that register from the maximally mixed reference law. -/
private theorem complement_bound {L q : ℕ}
    (ent : QuantumEntropyLaws q) (Ω : Config (Site L) q → ℂ) (hu : vecNormSq Ω = 1)
    (A : Finset (Site L)) :
    ent.S (fun p : Config (Site L) q × Fin 1 => Ω p.1) (A,false) ≤
      ent.S (fun p : Config (Site L) q × Fin 1 => Ω p.1) (Aᶜ,false) := by
  let ψ := fun p : Config (Site L) q × Fin 1 => Ω p.1
  let V := Matrix.of fun i (_ : Fin 1) => Ω i
  have hV : RangeIsometry V (V * Vᴴ) := by
    refine ⟨?_, rfl⟩
    ext i j
    have he := Frames.energy Ω
    rw [hu, Complex.ofReal_one] at he
    rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
    exact he
  have hψ : vecNormSq ψ = 1 := by
    simpa only [ψ, vecNormSq, Fintype.sum_prod_type, Fin.sum_univ_one] using hu
  have hzero : ent.S ψ (∅,true) = 0 := by
    have he : purifiedState V = ψ := by
      funext x
      simp [purifiedState, V, ψ]
    simpa only [he, Nat.cast_one, Real.log_one] using ent.ref_max_mixed le_rfl V _ hV
  change ent.S ψ (A,false) ≤ ent.S ψ (Aᶜ,false)
  rw [ent.purity ψ _ hψ]
  simpa [subsysCompl, hzero] using EntropyChain.subadd ent hψ
    (show Disjoint Aᶜ (∅ : Finset (Site L)) by simp) true

/-- Every band vector, with no local indistinguishability assumption. -/
theorem thm_1_3_all_states_area_of_pins
    (pins : ExteriorPinLemma) (spec : PinnedSpectrumLemma)
    (q ρ g : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (_hρ : 1 ≤ ρ) (hg : 1 ≤ g) (_hJ : 0 < J) (hΔ : 0 < Δ)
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
  classical
  obtain ⟨τ, δ, w₀, C, hτ, hτ', hd, hd', hw₀, hsmall, hc, good⟩ :=
    goodSquares pins spec hAna hg hΔ
  let p := hAna.cPatch τ
  have hp : 1000 ≤ p := hAna.cPatch_ge τ hτ hτ'
  obtain ⟨s₁, N, count⟩ := badCount hAna p (colorCount p) δ hd hd'
  let s₀ := max s₁ (hAna.sMin τ)
  have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  obtain ⟨K, hK, hall⟩ := area_of_step p s₀ N hc hlog
  refine ⟨K, w₀, hK, hw₀, ?_⟩
  intro geom L m E₀ w H P V Ω A hL hm hmg hw hw' hband hV hΩ hin
  let ψ := fun x : Config (Site L) q × Fin 1 => Ω x.1
  let S := fun X => ent.S ψ (X, false)
  have hψ : vecNormSq ψ = 1 := by
    simpa only [ψ, vecNormSq, Fintype.sum_prod_type, Fin.sum_univ_one] using hΩ
  refine hall geom L S (fun B => ent.dim_bound ψ B hψ) (complement_bound ent Ω hΩ) ?_ A
  intro s hs hs₀ hfit X
  obtain ⟨ha, hb⟩ := max_le_iff.mp hs₀
  refine one_step S (ent.empty ψ hψ) (fun _ _ h => EntropyChain.subadd ent hψ h false)
    hc s N hs X ?_
  intro j hj
  let Z' := Z geom L s j p hL
  let B := (tiles L s j).filter (fun i => IsDeltaBad P (Z' i) δ)
  have sub : B ⊆ tiles L s j := filter_subset _ _
  have hx (i : Index) : piece X s j i ⊆ box L s j i := by
    intro x h
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  have hn : B.card ≤ N := count H P V hmg hw (hw'.trans hsmall) hband hV ha B Z' (color p)
    (fun i _ => Z_card_le geom L s j p hL i)
    (fun i hi => (mem_filter.mp hi).2)
    (fun _ hi _ hk hne hcol => Z_separated geom hL hs hj (sub hi) (sub hk) hne hcol)
  refine ⟨B, sub, hn, fun i _ => (card_le_card (hx i)).trans (box_card_le L j hs i), ?_⟩
  intro i hi hgood
  have hcomm : IsDeltaCommuting P (Z' i) δ :=
    Classical.byContradiction fun ht => hgood (mem_filter.mpr ⟨hi,ht⟩)
  have hresult := good H P V Ω (box L s j i) (Z' i) (center L s j hL i)
    hL hm hmg hw hw' hband hV hΩ hin hb hfit (box_rect geom hL hs hi)
    (box_card_le L j hs i) (box_distInf_le geom hL hs hi) (Finset.Subset.refl _)
    (box_far_of_notMem_Z geom hL hs hp hi) hcomm _ (hx i)
  exact hresult.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (ambBoundaryCard_le_per geom _)) hc)

end QuantumStorageAreaLaw
