-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.Tiles
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! Perimeter under subdivision by a translated square grid. -/

public section
namespace QuantumStorageAreaLaw.Tiles

open Finset

variable {L : ℕ}

private def neighbors (x : Site L) : Finset (Site L) :=
  univ.filter fun y => distL1 .openGrid L x y = 1

private def padding (x : Site L) : ℕ :=
  (if x.1.val = 0 then 1 else 0) + (if x.1.val + 1 = L then 1 else 0) +
  (if x.2.val = 0 then 1 else 0) + (if x.2.val + 1 = L then 1 else 0)

private def outgoing (A : Finset (Site L)) (x : Site L) : ℕ :=
  (neighbors x \ A).card + padding x

/-- Count each edge at its endpoint in the set, including edges to the exterior. -/
private theorem per_eq_sum (A : Finset (Site L)) :
    per A = ∑ x ∈ A, outgoing A x := by
  have he : edgeBoundaryCard .openGrid L A = ∑ x ∈ A, (neighbors x \ A).card := by
    rw [edgeBoundaryCard, card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    have h : Aᶜ.filter (fun y => distL1 .openGrid L x y = 1) = neighbors x \ A := by
      ext y
      simp [neighbors, and_comm]
    rw [← h, card_filter]
  simp only [per, ambBoundaryCard, he, openGridPaddingEdges, card_filter, outgoing, padding,
    sum_add_distrib]

/-- Joining disjoint sets can only remove edges from their combined perimeter. -/
theorem per_union_le (X Y : Finset (Site L)) (h : Disjoint X Y) :
    per (X ∪ Y) ≤ per X + per Y := by
  have mono {A B : Finset (Site L)} (hAB : A ⊆ B) (x : Site L) :
      outgoing B x ≤ outgoing A x :=
    Nat.add_le_add_right (card_le_card (sdiff_subset_sdiff_right _ hAB)) _
  rw [per_eq_sum, per_eq_sum, per_eq_sum, sum_union h]
  exact Nat.add_le_add (sum_le_sum fun x _ => mono subset_union_left x)
    (sum_le_sum fun x _ => mono subset_union_right x)

private theorem card_neighbors_le (x : Site L) : (neighbors x).card ≤ 4 := by
  let coords : Site L → Index := fun y => (y.1.val, y.2.val)
  have hinj : Function.Injective coords :=
    fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hsub : (neighbors x).image coords ⊆
      {(x.1.val + 1, x.2.val), (x.1.val - 1, x.2.val),
       (x.1.val, x.2.val + 1), (x.1.val, x.2.val - 1)} := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have h := (mem_filter.mp hy).2
    simp only [distL1, coordDist] at h
    simp only [coords, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  rw [← card_image_of_injective _ hinj]
  exact (card_le_card hsub).trans card_le_four

/-- The quotient grows by just one over a full period. Two distinct jumps
would contradict monotonicity between the jumps. -/
private theorem jump_unique {a s j k : ℕ} (hj : j < s) (hk : k < s)
    (hj' : (a + j) / s ≠ (a + 1 + j) / s)
    (hk' : (a + k) / s ≠ (a + 1 + k) / s) : j = k := by
  have bound {u v : ℕ} (hv : v < s)
      (hu' : (a + u) / s ≠ (a + 1 + u) / s)
      (hv' : (a + v) / s ≠ (a + 1 + v) / s) : v ≤ u := by
    by_contra! huv
    have mono {p q : ℕ} (h : p ≤ q) : p / s ≤ q / s := Nat.div_le_div_right h
    have hlo : a / s ≤ (a + u) / s := mono (by omega)
    have h₁ : (a + u) / s ≤ (a + 1 + u) / s := mono (by omega)
    have hmid : (a + 1 + u) / s ≤ (a + v) / s := mono (by omega)
    have h₂ : (a + v) / s ≤ (a + 1 + v) / s := mono (by omega)
    have hhi : (a + 1 + v) / s ≤ (a + s) / s := mono (by omega)
    rw [Nat.add_div_right a (by omega)] at hhi
    omega
  exact Nat.le_antisymm (bound hj hk' hj') (bound hk hj' hk')

private theorem coord_cut_unique {a b s j k : ℕ} (hab : a + 1 = b ∨ b + 1 = a)
    (hj : j < s) (hk : k < s) (hj' : (a + j) / s ≠ (b + j) / s)
    (hk' : (a + k) / s ≠ (b + k) / s) : j = k := by
  rcases hab with rfl | rfl
  · exact jump_unique hj hk hj' hk'
  · exact jump_unique hj hk hj'.symm hk'.symm

private theorem cut_count_le_one (s : ℕ) (x y : Site L) (hxy : distL1 .openGrid L x y = 1) :
    ((range s).filter fun j => tile s j x ≠ tile s j y).card ≤ 1 := by
  refine card_le_one.mpr fun j hj k hk => ?_
  simp only [mem_filter, mem_range] at hj hk
  have h : ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2.val = y.2.val) ∨
      ((x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1.val = y.1.val) := by
    simp only [distL1, coordDist] at hxy
    omega
  rcases h with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · simp only [tile, h₂, ne_eq, Prod.mk.injEq, and_true] at hj hk
    exact coord_cut_unique h₁ hj.1 hk.1 hj.2 hk.2
  · simp only [tile, h₁, ne_eq, Prod.mk.injEq, true_and] at hj hk
    exact coord_cut_unique h₂ hj.1 hk.1 hj.2 hk.2

private def crossing (s j : ℕ) (x : Site L) : Finset (Site L) :=
  (neighbors x).filter fun y => tile s j x ≠ tile s j y

private theorem sum_crossing_le (s : ℕ) (x : Site L) :
    ∑ j ∈ range s, (crossing s j x).card ≤ 4 := by
  simp only [crossing, card_filter]
  rw [sum_comm]
  refine le_trans ?_ (card_neighbors_le x)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun y hy => ?_
  rw [← card_filter]
  exact cut_count_le_one s x y (mem_filter.mp hy).2

/-- Each new outgoing edge crosses a tile boundary. Padding is unchanged. -/
private theorem outgoing_piece_le (A : Finset (Site L)) (s j : ℕ) (i : Index)
    (x : Site L) (hx : x ∈ piece A s j i) :
    outgoing (piece A s j i) x ≤ outgoing A x + (crossing s j x).card := by
  have hsub : neighbors x \ piece A s j i ⊆ (neighbors x \ A) ∪ crossing s j x := by
    intro y hy
    obtain ⟨hn, hp⟩ := mem_sdiff.mp hy
    by_cases h : y ∈ A
    · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn, fun e => ?_⟩))
      exact hp (mem_filter.mpr ⟨h, e.symm.trans (mem_filter.mp hx).2⟩)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hn, h⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  unfold outgoing
  omega

private theorem per_pieces_le (A : Finset (Site L)) (s j : ℕ) :
    ∑ i ∈ tiles L s j, per (piece A s j i) ≤
      per A + ∑ x ∈ A, (crossing s j x).card := by
  have hmem : ∀ x ∈ A, tile s j x ∈ tiles L s j :=
    fun x _ => mem_image_of_mem _ (mem_univ x)
  rw [per_eq_sum, ← sum_add_distrib, ← sum_fiberwise_of_maps_to hmem]
  refine sum_le_sum fun i _ => ?_
  rw [per_eq_sum]
  exact sum_le_sum (outgoing_piece_le A s j i)

/-- Over all translations, the total excess perimeter is at most four per site. -/
theorem sum_per_pieces_le (L s : ℕ) (A : Finset (Site L)) :
    (∑ j ∈ range s, ∑ i ∈ tiles L s j, per (piece A s j i)) ≤
      s * per A + 4 * A.card := by
  refine (sum_le_sum fun j _ => per_pieces_le A s j).trans ?_
  rw [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul, sum_comm]
  refine Nat.add_le_add_left ?_ _
  rw [Nat.mul_comm, ← Nat.nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => sum_crossing_le s x

/-- Some translation of the square grid cuts the set with at most the
average excess perimeter. -/
theorem exists_shift_per_le (L s : ℕ) (A : Finset (Site L)) (hs : 1 ≤ s) :
    ∃ j < s, s * (∑ i ∈ tiles L s j, per (piece A s j i)) ≤
      s * per A + 4 * A.card := by
  let f (j : ℕ) := ∑ i ∈ tiles L s j, per (piece A s j i)
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range s) f ⟨0, mem_range.mpr hs⟩
  refine ⟨j, mem_range.mp hj, le_trans ?_ (sum_per_pieces_le L s A)⟩
  simpa only [card_range, Nat.nsmul_eq_mul] using card_nsmul_le_sum (range s) f (f j) hmin

end QuantumStorageAreaLaw.Tiles
