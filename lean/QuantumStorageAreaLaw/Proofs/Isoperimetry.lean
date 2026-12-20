-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Lattice
import Mathlib.Tactic.Linarith

/-! Grid isoperimetry by projecting the inner endpoints of boundary edges.
For open grids, each side contributes at most twice the boundary size. -/

public section
namespace QuantumStorageAreaLaw
namespace GridLines

open Finset
variable {L : ℕ} {geom : Geometry} {A : Finset (Site L)}

private theorem constantLine (P : Fin L → Prop)
    (step : ∀ i j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → P i → P j)
    (i j : Fin L) (hi : P i) : P j := by
  have hzero : 0 < L := Nat.zero_lt_of_lt i.isLt
  have h (k : ℕ) (hk : k < L) : P ⟨k, hk⟩ ↔ P ⟨0, hzero⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine Iff.trans ?_ (ih (by omega))
      constructor
      · exact step _ _ (Or.inr rfl)
      · exact step _ _ (Or.inl rfl)
  exact (h j j.isLt).mpr ((h i i.isLt).mp hi)

private def boundaryLines (geom : Geometry) (A : Finset (Site L))
    (proj : Site L → Fin L) : Finset (Fin L) :=
  ((A ×ˢ Aᶜ).filter (fun p => distL1 geom L p.1 p.2 = 1)).image (fun p => proj p.1)

private theorem along {proj : Site L → Fin L} {a : Fin L}
    (f : Fin L → Site L) (hproj : ∀ j, proj (f j) = a)
    (hadj : ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → distL1 geom L (f i) (f j) = 1)
    (ha : a ∉ boundaryLines geom A proj) (i j : Fin L) (hi : f i ∈ A) : f j ∈ A := by
  refine constantLine (fun k => f k ∈ A) ?_ i j hi
  intro k l hkl hk
  by_contra hl
  exact ha (mem_image.mpr ⟨(f k, f l), mem_filter.mpr
    ⟨mem_product.mpr ⟨hk, mem_compl.mpr hl⟩, hadj _ _ hkl⟩, hproj _⟩)

private theorem row {x : Fin L} (hx : x ∉ boundaryLines geom A Prod.fst)
    (i j : Fin L) (hi : (x, i) ∈ A) : (x, j) ∈ A := by
  refine along (fun k => (x,k)) (fun _ => rfl) ?_ hx i j hi
  intro u v huv
  cases geom <;> simp only [distL1, coordDist] <;> omega

private theorem col {y : Fin L} (hy : y ∉ boundaryLines geom A Prod.snd)
    (i j : Fin L) (hi : (i, y) ∈ A) : (j, y) ∈ A := by
  refine along (fun k => (k,y)) (fun _ => rfl) ?_ hy i j hi
  intro u v huv
  cases geom <;> simp only [distL1, coordDist] <;> omega

private theorem complement_large (hHalf : 2 * A.card ≤ L * L)
    (h : 2 * edgeBoundaryCard geom L A < L) :
    L * edgeBoundaryCard geom L A < Aᶜ.card := by
  have hc : A.card + Aᶜ.card = L * L := by
    simp [Site]
  have hl : 0 < L := by omega
  nlinarith only [hc, hHalf, Nat.mul_lt_mul_of_pos_left h hl]

/-- If the perimeter is small, every occupied line has a boundary edge. -/
private theorem projections (hHalf : 2 * A.card ≤ L * L)
    (h : 2 * edgeBoundaryCard geom L A < L) :
    (A.image Prod.fst).card ≤ edgeBoundaryCard geom L A ∧
    (A.image Prod.snd).card ≤ edgeBoundaryCard geom L A := by
  have hc := complement_large hHalf h
  constructor
  · suffices hs : A.image Prod.fst ⊆ boundaryLines geom A Prod.fst from
      (card_le_card hs).trans card_image_le
    intro x hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hx
    by_contra ha
    have hs : Aᶜ ⊆ univ ×ˢ boundaryLines geom A Prod.snd := by
      rintro ⟨u,v⟩ huv
      refine mem_product.mpr ⟨mem_univ _, ?_⟩
      by_contra hv
      exact (mem_compl.mp huv) (col hv a u (row ha b v hab))
    apply hc.not_ge
    refine (card_le_card hs).trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ card_image_le
  · suffices hs : A.image Prod.snd ⊆ boundaryLines geom A Prod.snd from
      (card_le_card hs).trans card_image_le
    intro y hy
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hy
    by_contra hb
    have hs : Aᶜ ⊆ boundaryLines geom A Prod.fst ×ˢ univ := by
      rintro ⟨u,v⟩ huv
      refine mem_product.mpr ⟨?_, mem_univ _⟩
      by_contra hu
      exact (mem_compl.mp huv) (row hu b v (col hb a u hab))
    apply hc.not_ge
    refine (card_le_card hs).trans ?_
    rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ card_image_le

private theorem side (A : Finset (Site L)) (proj : Site L → Fin L)
    (p : Site L → Prop) [DecidablePred p]
    (hinj : ∀ x y, p x → p y → proj x = proj y → x = y) :
    (A.filter p).card ≤ (A.image proj).card := by
  rw [← card_image_of_injOn (f := proj) (s := A.filter p)
    (fun x hx y hy => hinj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)]
  exact card_le_card (image_mono proj (filter_subset _ _))

theorem padding (A : Finset (Site L)) :
    openGridPaddingEdges L A ≤ 2 * (A.image Prod.snd).card + 2 * (A.image Prod.fst).card := by
  have h₁ := side A Prod.snd (fun x => x.1.val = 0) (by
    intro x y hx hy he
    exact Prod.ext (Fin.ext (hx.trans hy.symm)) he)
  have h₂ := side A Prod.snd (fun x => x.1.val + 1 = L) (by
    intro x y hx hy he
    exact Prod.ext (Fin.ext (Nat.succ.inj (hx.trans hy.symm))) he)
  have h₃ := side A Prod.fst (fun x => x.2.val = 0) (by
    intro x y hx hy he
    exact Prod.ext he (Fin.ext (hx.trans hy.symm)))
  have h₄ := side A Prod.fst (fun x => x.2.val + 1 = L) (by
    intro x y hx hy he
    exact Prod.ext he (Fin.ext (Nat.succ.inj (hx.trans hy.symm))))
  unfold openGridPaddingEdges
  omega

theorem iso (geom : Geometry) (A : Finset (Site L)) (hh : 2 * A.card ≤ L * L) :
    A.card ≤ 2 * (edgeBoundaryCard geom L A) ^ 2 ∧
    openGridPaddingEdges L A ≤ 8 * edgeBoundaryCard geom L A := by
  have hpad := padding A
  rcases le_or_gt L (2 * edgeBoundaryCard geom L A) with h | h
  · have hsq := Nat.mul_le_mul h h
    have hr : (A.image Prod.fst).card ≤ L := by simpa using card_le_univ (A.image Prod.fst)
    have hc : (A.image Prod.snd).card ≤ L := by simpa using card_le_univ (A.image Prod.snd)
    exact ⟨by nlinarith only [hh, hsq], by omega⟩
  · obtain ⟨hr, hc⟩ := projections hh h
    have hs : A ⊆ A.image Prod.fst ×ˢ A.image Prod.snd := fun x hx =>
      mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
    have ha := card_le_card hs
    rw [card_product] at ha
    exact ⟨by nlinarith only [ha.trans (Nat.mul_le_mul hr hc),
      Nat.zero_le (edgeBoundaryCard geom L A ^ 2)], by omega⟩

end GridLines

theorem lem_5_10_isoperimetry_proof (geom : Geometry) (L : ℕ) (A : Finset (Site L))
    (hHalf : 2 * A.card ≤ L * L) :
    A.card ≤ 2 * (edgeBoundaryCard geom L A) ^ 2 ∧
    (geom = .openGrid → openGridPaddingEdges L A ≤ 12 * edgeBoundaryCard .openGrid L A) := by
  refine ⟨(GridLines.iso geom A hHalf).1, fun h => ?_⟩
  have hp := (GridLines.iso .openGrid A hHalf).2
  omega

end QuantumStorageAreaLaw
