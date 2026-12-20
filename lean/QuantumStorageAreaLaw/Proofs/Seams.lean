-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.Tiles
import QuantumStorageAreaLaw.Proofs.Isoperimetry

/-! Comparing the padded planar perimeter with open and periodic edge boundaries. -/

public section
namespace QuantumStorageAreaLaw.Tiles

open Finset

variable {L : ℕ}

/-- Every open-grid bond survives the periodic identification. -/
theorem open_edgeBoundaryCard_le (geom : Geometry) (A : Finset (Site L)) :
    edgeBoundaryCard .openGrid L A ≤ edgeBoundaryCard geom L A := by
  apply card_le_card
  intro p hp
  obtain ⟨hm, hd⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hm, ?_⟩
  cases geom with
  | openGrid => exact hd
  | torus =>
    simp only [distL1, coordDist] at hd ⊢
    omega

private theorem torus_zero {a b : Fin L} (h : coordDist .torus L a b = 0) : a = b := by
  apply Fin.ext
  simp only [coordDist] at h
  omega

private theorem torus_one {a b : Fin L} (h : coordDist .torus L a b = 1) :
    coordDist .openGrid L a b = 1 ∨ ((a.val = 0 ∨ a.val + 1 = L) ∧ a.rev = b) := by
  simp only [coordDist, Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

private theorem torus_step {x y : Site L} (h : distL1 .torus L x y = 1) :
    distL1 .openGrid L x y = 1 ∨
    ((x.1.val = 0 ∨ x.1.val + 1 = L) ∧ (x.1.rev, x.2) = y) ∨
    ((x.2.val = 0 ∨ x.2.val + 1 = L) ∧ (x.1, x.2.rev) = y) := by
  unfold distL1 at h ⊢
  rcases Nat.add_eq_one_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have he := torus_zero h₁
    rcases torus_one h₂ with ho | ⟨hf, hr⟩
    · exact Or.inl (by rw [ho, he]; simp [coordDist])
    · exact Or.inr (Or.inr ⟨hf, Prod.ext he hr⟩)
  · have he := torus_zero h₂
    rcases torus_one h₁ with ho | ⟨hf, hr⟩
    · exact Or.inl (by rw [ho, he]; simp [coordDist])
    · exact Or.inr (Or.inl ⟨hf, Prod.ext hr he⟩)

/-- A seam bond is determined by its inner endpoint and the face it crosses.
The two axes are counted separately, including at corners. -/
private theorem torus_le_per (A : Finset (Site L)) :
    edgeBoundaryCard .torus L A ≤ per A := by
  let B := (A ×ˢ Aᶜ).filter (fun p => distL1 .openGrid L p.1 p.2 = 1)
  let X := ((A.filter (fun x => x.1.val = 0)) ∪ (A.filter (fun x => x.1.val + 1 = L))).image
    (fun x => (x, (x.1.rev, x.2)))
  let Y := ((A.filter (fun x => x.2.val = 0)) ∪ (A.filter (fun x => x.2.val + 1 = L))).image
    (fun x => (x, (x.1, x.2.rev)))
  have cover : (A ×ˢ Aᶜ).filter (fun p => distL1 .torus L p.1 p.2 = 1) ⊆ B ∪ (X ∪ Y) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hm, hd⟩ := mem_filter.mp hp
    have hx : x ∈ A := (mem_product.mp hm).1
    simp only [mem_union]
    rcases torus_step hd with ho | ⟨hf, hr⟩ | ⟨hf, hr⟩
    · exact .inl (mem_filter.mpr ⟨hm, ho⟩)
    · refine .inr (.inl (mem_image.mpr ⟨x, ?_, Prod.ext rfl hr⟩))
      simpa only [mem_union, mem_filter, hx, true_and] using hf
    · refine .inr (.inr (mem_image.mpr ⟨x, ?_, Prod.ext rfl hr⟩))
      simpa only [mem_union, mem_filter, hx, true_and] using hf
  unfold per ambBoundaryCard
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  unfold openGridPaddingEdges
  rw [Nat.add_assoc]
  exact (card_union_le X Y).trans (Nat.add_le_add
    (card_image_le.trans (card_union_le _ _)) (card_image_le.trans (card_union_le _ _)))

/-- The padded planar perimeter covers the ambient boundary in either geometry. -/
theorem ambBoundaryCard_le_per (geom : Geometry) (A : Finset (Site L)) :
    ambBoundaryCard geom L A ≤ per A := by
  cases geom with
  | openGrid => exact le_rfl
  | torus => exact torus_le_per A

/-- On the smaller side of a cut, padding costs at most eight times the edge boundary. -/
theorem per_le_nine_mul_edgeBoundaryCard (geom : Geometry) (A : Finset (Site L))
    (hHalf : 2 * A.card ≤ L * L) : per A ≤ 9 * edgeBoundaryCard geom L A := by
  have he := open_edgeBoundaryCard_le geom A
  have hp := (GridLines.iso geom A hHalf).2
  simp only [per, ambBoundaryCard]
  omega

/-- Reversing each directed boundary bond exchanges the two sides of a cut. -/
theorem edgeBoundaryCard_compl (geom : Geometry) (A : Finset (Site L)) :
    edgeBoundaryCard geom L Aᶜ = edgeBoundaryCard geom L A := by
  have symm (a b : Fin L) : coordDist geom L a b = coordDist geom L b a := by
    cases geom <;> simp only [coordDist] <;> omega
  unfold edgeBoundaryCard
  rw [compl_compl]
  apply card_bijective Prod.swap Prod.swap_bijective
  rintro ⟨x, y⟩
  rw [mem_filter, mem_filter, mem_product, mem_product]
  simp only [Prod.swap_prod_mk, distL1, symm x.1 y.1, symm x.2 y.2, and_comm]

/-- A nonempty region has positive ambient boundary, except possibly the entire torus. -/
theorem one_le_ambBoundaryCard (geom : Geometry) (A : Finset (Site L))
    (hA : A.Nonempty) (ht : geom = .torus → A.card < L * L) :
    1 ≤ ambBoundaryCard geom L A := by
  have ha := card_pos.mpr hA
  have hc : A.card + Aᶜ.card = L * L := by simp [Site]
  by_cases hfull : Aᶜ.card = 0
  · have hu := (compl_eq_empty_iff A).mp (card_eq_zero.mp hfull)
    obtain ⟨x, _⟩ := hA
    let z : Fin L := ⟨0, Nat.zero_lt_of_lt x.1.isLt⟩
    have hp : 0 < (A.filter (fun y => y.1.val = 0)).card :=
      card_pos.mpr ⟨(z, z), mem_filter.mpr ⟨hu ▸ mem_univ _, rfl⟩⟩
    cases geom with
    | torus => have := ht rfl; omega
    | openGrid =>
      simp only [ambBoundaryCard, openGridPaddingEdges]
      omega
  have he : 1 ≤ edgeBoundaryCard geom L A := by
    by_contra! hn
    have hz : edgeBoundaryCard geom L A = 0 := by omega
    by_cases hHalf : 2 * A.card ≤ L * L
    · have h := (GridLines.iso geom A hHalf).1
      rw [hz] at h
      omega
    · have h := (GridLines.iso geom Aᶜ (by omega)).1
      rw [edgeBoundaryCard_compl, hz] at h
      omega
  cases geom <;> simp only [ambBoundaryCard] <;> omega

end QuantumStorageAreaLaw.Tiles
