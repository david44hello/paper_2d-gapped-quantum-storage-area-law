-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.EntropyChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Checkerboard purification and the angular input. -/

public section
namespace QuantumStorageAreaLaw
namespace Board

open Finset Matrix
open scoped Kronecker
variable {q L D R l s ρ : ℕ} {geom : Geometry} {J γ κ : ℝ}
  {ent : QuantumEntropyLaws q} {ψ : Config (Site L) q × Fin D → ℂ}

private theorem color_bound (ent : QuantumEntropyLaws q) (hψ : vecNormSq ψ = 1)
    (P : IntervalPartition geom L l) (hs : 1 ≤ s) (C : ℝ)
    (sep : ∀ a b a' b' : Fin P.k, cellIsBlack a b = cellIsBlack a' b' →
      (a,b) ≠ (a',b') → ∀ x ∈ P.cell a b, x ∉ P.cornerBuffer s →
      ∀ y ∈ P.cell a' b', max s (P.cellCornerDist a b x) ≤ distInf geom L x y)
    (per : ∀ a b : Fin P.k, ∀ X U : Finset (Site L), X ⊆ P.cell a b → Disjoint X U →
      (∀ x ∈ X, ∀ y ∈ U, max s (P.cellCornerDist a b x) ≤ distInf geom L x y) →
      condMutualInfo (ent.S ψ) (X, false) (∅, true) (U, false) ≤ C)
    (S : Finset (Fin P.k × Fin P.k))
    (hc : ∀ i ∈ S, ∀ j ∈ S, cellIsBlack i.1 i.2 = cellIsBlack j.1 j.2) :
    mutualInfo (ent.S ψ)
      (S.biUnion (fun i => P.cell i.1 i.2 \ P.cornerBuffer s), false) (∅, true) ≤
        (S.card : ℝ) * C := by
  apply EntropyChain.family ent hψ
  intro i hi t ht hit
  have hfar : ∀ x ∈ P.cell i.1 i.2 \ P.cornerBuffer s,
      ∀ y ∈ t.biUnion (fun j => P.cell j.1 j.2 \ P.cornerBuffer s),
        max s (P.cellCornerDist i.1 i.2 x) ≤ distInf geom L x y := by
    intro x hx y hy
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
    exact sep _ _ _ _ (hc i hi j (ht hj)) (fun he => hit ((show i = j from he).symm ▸ hj))
      x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 y (mem_sdiff.mp hyj).1
  refine per i.1 i.2 _ _ sdiff_subset ?_ hfar
  refine disjoint_left.mpr fun x hx hx' => ?_
  have h : s ≤ distInf geom L x x := (le_max_left _ _).trans (hfar x hx x hx')
  cases geom <;> simp [distInf, coordDist] at h <;> omega

/-- Both information chains are evaluated on the same purification. Only
the one-cell estimates may use auxiliary states that vary with the cell. -/
theorem twoColors (ent : QuantumEntropyLaws q) (hψ : vecNormSq ψ = 1)
    (P : IntervalPartition geom L l) (hs : 1 ≤ s) (C : ℝ)
    (hc : ∀ x : Site L, ∃ a b, x ∈ P.cell a b)
    (sep : ∀ a b a' b' : Fin P.k, cellIsBlack a b = cellIsBlack a' b' →
      (a,b) ≠ (a',b') → ∀ x ∈ P.cell a b, x ∉ P.cornerBuffer s →
      ∀ y ∈ P.cell a' b', max s (P.cellCornerDist a b x) ≤ distInf geom L x y)
    (per : ∀ a b : Fin P.k, ∀ X U : Finset (Site L), X ⊆ P.cell a b → Disjoint X U →
      (∀ x ∈ X, ∀ y ∈ U, max s (P.cellCornerDist a b x) ≤ distInf geom L x y) →
      condMutualInfo (ent.S ψ) (X, false) (∅, true) (U, false) ≤ C) :
    2 * ent.S ψ (∅, true) ≤ ((P.k * P.k : ℕ) : ℝ) * C +
      2 * ((P.cornerBuffer s).card : ℝ) * Real.log (q : ℝ) := by
  let black := fun i : Fin P.k × Fin P.k => cellIsBlack i.1 i.2 = true
  let T := P.cornerBuffer s
  let X := fun i : Fin P.k × Fin P.k => P.cell i.1 i.2 \ T
  let S := univ.filter black
  let W := univ.filter (fun i => ¬ black i)
  have hS := color_bound ent hψ P hs C sep per S (fun i hi j hj =>
    (show cellIsBlack i.1 i.2 = true from (mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm)
  have hW := color_bound ent hψ P hs C sep per W (by
    intro i hi j hj
    simp [W, black] at hi hj
    rw [hi, hj])
  have hcov : S.biUnion X ∪ (W.biUnion X ∪ T) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ T
    · exact mem_union_right _ (mem_union_right _ hx)
    obtain ⟨a,b,hab⟩ := hc x
    have hx' : x ∈ X (a,b) := mem_sdiff.mpr ⟨hab,hx⟩
    by_cases h : black (a,b)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨(a,b), mem_filter.mpr ⟨mem_univ _,h⟩, hx'⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
        ⟨(a,b), mem_filter.mpr ⟨mem_univ _,h⟩, hx'⟩))
  have hd : Disjoint (W.biUnion X) T := by
    refine disjoint_left.mpr fun x hx => ?_
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp h).2
  have hcount : S.card + W.card = P.k * P.k := by
    simpa [S, W] using card_filter_add_card_filter_not (s := univ) black
  refine (EntropyChain.cancel ent hψ hcov hd).trans ?_
  rw [← hcount, Nat.cast_add, add_mul, mul_assoc 2 _ (Real.log _)]
  exact add_le_add (add_le_add hS hW) (mul_le_mul_of_nonneg_left
    (ent.dim_bound ψ T hψ) (by norm_num))

theorem oneCell (ang : AngularDecouplingInput q ρ J γ κ ent)
    (H : AdmissibleHam geom L q ρ J) (P : IntervalPartition geom L l)
    (a b : Fin P.k) (Q : Finset (Site L))
    (K : Matrix (Config {z : Site L // z ∉ Q} q × Fin D)
      (Config {z : Site L // z ∉ Q} q × Fin D) ℂ)
    (E₀ : ℝ) (X U : Finset (Site L)) (center : Site L)
    (hl : ang.lStar ≤ l) (ht : geom = .torus → 2 * ang.cPatch * l + 4 < L)
    (hQ : supBall geom L center (ang.cPatch * l) ⊆ Q)
    (hcenter : ∀ x ∈ P.cell a b, distInf geom L x center ≤ l)
    (hx : X ⊆ P.cell a b) (hdis : Disjoint X U)
    (hk : K.IsHermitian) (hn : OpNormLe K κ)
    (hg : HasUniqueGroundState (H.toMatrix ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) +
      embedExtOp Q K) ψ E₀ γ)
    (hsep : ∀ x ∈ X, ∀ y ∈ U,
      max ang.sStar (P.cellCornerDist a b x) ≤ distInf geom L x y)
    (hbound : ∀ x, P.cellCornerDist a b x ≤ l) :
    condMutualInfo (ent.S ψ) (X, false) (∅, true) (U, false) ≤ ang.cAng := by
  let far := univ.filter (fun y => ∀ x ∈ P.cell a b, 6 * l < distInf geom L x y)
  have hd : Disjoint X (U ∪ far) := by
    refine disjoint_union_right.mpr ⟨hdis, disjoint_left.mpr fun x hxt hxf => ?_⟩
    have hh := (mem_filter.mp hxf).2 x (hx hxt)
    cases geom <;> simp [distInf, coordDist] at hh
  refine (EntropyChain.conditional_le ent hg.unit hd subset_union_left).trans
    (ang.decouple H P a b Q K ψ E₀ X (U ∪ far) center hl ht hQ hcenter hx hd
      (fun y hy => mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hy⟩)) hk hn hg ?_)
  intro x hxt y hy
  rcases mem_union.mp hy with hu | hf
  · exact (hsep x hxt y hu).trans (by omega)
  · have hgt := (mem_filter.mp hf).2 x (hx hxt)
    have hc := hbound x
    have hs := ang.lStar_gt
    omega

end Board
end QuantumStorageAreaLaw
