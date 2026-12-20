-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.Tiles
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import QuantumStorageAreaLaw.Proofs.GridCuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Refine the still-uncontrolled sites together. Each scale can use its own
translated grid. The excess over the perimeter bound is the quantity iterated. -/

public section
namespace QuantumStorageAreaLaw.Tiles

open Finset
variable {L : ℕ}

private theorem parts_disjoint (A : Finset (Site L)) (s j : ℕ)
    {i : Index} {I : Finset Index} (hi : i ∉ I) :
    Disjoint (piece A s j i) (I.biUnion (piece A s j)) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨k, hk, h⟩ := mem_biUnion.mp hx'
  have he : k = i := (mem_filter.mp h).2.symm.trans (mem_filter.mp hx).2
  exact hi (he ▸ hk)

private theorem sum_pieces {T : Type} [AddCommMonoid T] [PartialOrder T] [IsOrderedAddMonoid T]
    (f : Finset (Site L) → T) (h0 : f ∅ = 0)
    (hu : ∀ X Y, Disjoint X Y → f (X ∪ Y) ≤ f X + f Y)
    (A : Finset (Site L)) (s j : ℕ) (I : Finset Index) :
    f (I.biUnion (piece A s j)) ≤ ∑ i ∈ I, f (piece A s j i) := by
  induction I using Finset.induction_on with
  | empty => simp [h0]
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (hu _ _ (parts_disjoint A s j hi)).trans (add_le_add le_rfl ih)

/-- The entropy of the bad union is left intact, and its perimeter is
charged against the parts of the cut that the good cells did not use. -/
theorem split (S : Finset (Site L) → ℝ) (h0 : S ∅ = 0)
    (hu : ∀ X Y, Disjoint X Y → S (X ∪ Y) ≤ S X + S Y)
    {C : ℝ} (hc : 0 ≤ C) (A : Finset (Site L)) (s j : ℕ) (B : Finset Index)
    (hb : B ⊆ tiles L s j)
    (hg : ∀ i ∈ tiles L s j, i ∉ B → S (piece A s j i) ≤ C * per (piece A s j i)) :
    let U := B.biUnion (piece A s j)
    S A - C * (∑ i ∈ tiles L s j, (per (piece A s j i) : ℝ)) ≤ S U - C * per U := by
  let G := tiles L s j \ B
  let X := piece A s j
  have he : A = G.biUnion X ∪ B.biUnion X := by
    rw [← union_biUnion, show G ∪ B = tiles L s j from sdiff_union_of_subset hb]
    ext x
    simp only [mem_biUnion, X, piece, mem_filter]
    exact ⟨fun hx => ⟨tile s j x, mem_image_of_mem _ (mem_univ _), hx, rfl⟩,
      fun ⟨_, _, h, _⟩ => h⟩
  have hd : Disjoint (G.biUnion X) (B.biUnion X) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (parts_disjoint A s j (mem_sdiff.mp hi).2) hx hx'
  have hsg : S (G.biUnion X) ≤ C * ∑ i ∈ G, (per (X i) : ℝ) := by
    rw [Finset.mul_sum]
    exact (sum_pieces S h0 hu A s j G).trans (sum_le_sum fun i hi =>
      hg i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
  have hsb : (per (B.biUnion X) : ℝ) ≤ ∑ i ∈ B, (per (X i) : ℝ) := by
    exact_mod_cast sum_pieces per (by simp [per, ambBoundaryCard, edgeBoundaryCard,
      openGridPaddingEdges]) per_union_le A s j B
  have hsp : S A ≤ S (G.biUnion X) + S (B.biUnion X) := he ▸ hu _ _ hd
  have hp : (∑ i ∈ tiles L s j, (per (X i) : ℝ)) =
      (∑ i ∈ G, (per (X i) : ℝ)) + ∑ i ∈ B, (per (X i) : ℝ) :=
    (sum_sdiff hb).symm
  change S A - C * (∑ i ∈ tiles L s j, (per (X i) : ℝ)) ≤
    S (B.biUnion X) - C * per (B.biUnion X)
  rw [hp]
  linarith only [hsg, hsp, mul_le_mul_of_nonneg_left hsb hc]

/-- The unresolved union is small regardless of the original area. -/
theorem shrink (A : Finset (Site L)) (s j : ℕ) (B : Finset Index) {N : ℕ}
    (hb : B.card ≤ N) (hm : ∀ i ∈ B, (piece A s j i).card ≤ 4*s^2) :
    (B.biUnion (piece A s j)).card ≤ 4*N*s^2 := by
  calc
    _ ≤ ∑ i ∈ B, (piece A s j i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ B, 4*s^2 := sum_le_sum hm
    _ = B.card * (4*s^2) := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ N * (4*s^2) := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

/-- A new translate at this scale avoids any requirements of nesting. -/
theorem one_step (S : Finset (Site L) → ℝ) (h0 : S ∅ = 0)
    (hu : ∀ X Y, Disjoint X Y → S (X ∪ Y) ≤ S X + S Y)
    {C : ℝ} (hc : 0 ≤ C) (s N : ℕ) (hs : 1 ≤ s) (A : Finset (Site L))
    (h : ∀ j < s, ∃ B ⊆ tiles L s j, B.card ≤ N ∧
      (∀ i ∈ B, (piece A s j i).card ≤ 4*s^2) ∧
      ∀ i ∈ tiles L s j, i ∉ B → S (piece A s j i) ≤ C * per (piece A s j i)) :
    ∃ U : Finset (Site L), U.card ≤ 4*N*s^2 ∧
      S A - C * per A ≤ S U - C * per U + 4*C*(A.card : ℝ)/s := by
  obtain ⟨j, hj, hp⟩ := exists_shift_per_le L s A hs
  obtain ⟨B, hb, hn, hm, hg⟩ := h j hj
  refine ⟨B.biUnion (piece A s j), shrink A s j B hn hm, ?_⟩
  have hp' : (s:ℝ) * (∑ i ∈ tiles L s j, (per (piece A s j i):ℝ)) ≤
      s * (per A:ℝ) + 4 * A.card := by exact_mod_cast hp
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hsp := split S h0 hu hc A s j B hb hg
  dsimp only at hsp
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ hs').mpr
  linarith only [mul_le_mul_of_nonneg_right hsp hs'.le, mul_le_mul_of_nonneg_left hp' hc]

end QuantumStorageAreaLaw.Tiles
