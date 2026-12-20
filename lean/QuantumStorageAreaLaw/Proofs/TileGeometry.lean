-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.Tiles
public import Mathlib.Logic.Equiv.Fin.Basic
import QuantumStorageAreaLaw.Proofs.StorageGeometry

/-! Clipped translated boxes and separated families of their enlarged balls. -/

@[expose] public section

namespace QuantumStorageAreaLaw.Tiles

open Finset

variable {L s j R : ℕ} {i k : Index}

private theorem div_bounds {x a : ℕ} (hs : 1 ≤ s) :
    (x + j) / s = a ↔ a * s ≤ x + j ∧ x + j < a * s + s := by
  rw [← Nat.succ_mul, ← Nat.le_div_iff_mul_le hs, ← Nat.div_lt_iff_lt_mul hs]
  omega

private def strip (L s j a : ℕ) : Finset (Fin L) :=
  univ.filter (fun x => (x.val + j) / s = a)

private theorem box_product (L s j : ℕ) (i : Index) :
    box L s j i = strip L s j i.1 ×ˢ strip L s j i.2 := by
  ext x
  simp [box, piece, tile, strip, Prod.ext_iff]

private theorem strip_interval (geom : Geometry) (hs : 1 ≤ s) {a : ℕ}
    (hne : (strip L s j a).Nonempty) :
    ∃ d, 1 ≤ d ∧ d ≤ 2 * s ∧ IsInterval geom L d (strip L s j a) := by
  let lo := a * s - j
  let hi := min L (a * s + s - j)
  obtain ⟨x, hx⟩ := hne
  have h := (div_bounds hs).mp (mem_filter.mp hx).2
  have hlen : lo < hi := by omega
  have hstrip (y : Fin L) : y ∈ strip L s j a ↔ lo ≤ y.val ∧ y.val < hi := by
    simp only [strip, mem_filter, mem_univ, true_and, div_bounds hs]
    omega
  refine ⟨hi - lo, by omega, by omega, ?_⟩
  cases geom with
  | openGrid =>
    refine ⟨lo, by omega, ?_⟩
    ext y
    rw [hstrip, Nat.add_sub_of_le hlen.le]
    simp
  | torus =>
    refine ⟨lo, by omega, ?_⟩
    ext y
    rw [hstrip]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hy
      refine ⟨y.val - lo, by omega, ?_⟩
      rw [Nat.add_sub_of_le hy.1, Nat.mod_eq_of_lt y.isLt]
    · rintro ⟨t, ht, hy⟩
      rw [Nat.mod_eq_of_lt (by omega : lo + t < L)] at hy
      omega

/-- The clipped lower corner of a tile, clamped to the grid for unused indices. -/
def center (L s j : ℕ) (hL : 1 ≤ L) (i : Index) : Site L :=
  (⟨min (i.1 * s - j) (L - 1), by omega⟩, ⟨min (i.2 * s - j) (L - 1), by omega⟩)

theorem center_mem_box (hL : 1 ≤ L) (hs : 1 ≤ s) (hi : i ∈ tiles L s j) :
    center L s j hL i ∈ box L s j i := by
  obtain ⟨x, _, hx⟩ := mem_image.mp hi
  have lower (a : ℕ) (y : Fin L) (hy : (y.val + j) / s = a) :
      (min (a * s - j) (L - 1) + j) / s = a := by
    rw [div_bounds hs] at hy ⊢
    omega
  rw [box_product]
  exact mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, lower _ x.1 (congrArg Prod.fst hx)⟩,
     mem_filter.mpr ⟨mem_univ _, lower _ x.2 (congrArg Prod.snd hx)⟩⟩

/-- A represented tile is a rectangle in either geometry, including at the grid faces. -/
theorem box_rect (geom : Geometry) (hL : 1 ≤ L) (hs : 1 ≤ s) (hi : i ∈ tiles L s j) :
    IsRectBounded geom L (2 * s) (box L s j i) := by
  have hc := center_mem_box hL hs hi
  rw [box_product] at hc ⊢
  obtain ⟨hu, hv⟩ := mem_product.mp hc
  obtain ⟨d, hd, hd', hI⟩ := strip_interval geom hs ⟨_, hu⟩
  obtain ⟨e, he, he', hJ⟩ := strip_interval geom hs ⟨_, hv⟩
  exact ⟨d, e, hd, hd', he, he', _, _, hI, hJ, rfl⟩

private theorem strip_card_le (L j a : ℕ) (hs : 1 ≤ s) : (strip L s j a).card ≤ s := by
  have hsub : (strip L s j a).image Fin.val ⊆ (range s).image (fun t => a * s + t - j) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h := (div_bounds hs).mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨x.val + j - a * s, mem_range.mpr (by omega), by omega⟩
  rw [← card_image_of_injective _ Fin.val_injective]
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_range s))

theorem box_card_le (L j : ℕ) (hs : 1 ≤ s) (i : Index) :
    (box L s j i).card ≤ 4 * s ^ 2 := by
  rw [box_product, card_product, Nat.pow_two]
  exact (Nat.mul_le_mul (strip_card_le L j i.1 hs) (strip_card_le L j i.2 hs)).trans (by omega)

private theorem coord_close (geom : Geometry) (hs : 1 ≤ s) {a : ℕ} {x y : Fin L}
    (hx : x ∈ strip L s j a) (hy : y ∈ strip L s j a) : coordDist geom L x y ≤ s := by
  have h := (div_bounds hs).mp (mem_filter.mp hx).2
  have h' := (div_bounds hs).mp (mem_filter.mp hy).2
  cases geom <;> simp only [coordDist] <;> omega

theorem box_distInf_le (geom : Geometry) (hL : 1 ≤ L) (hs : 1 ≤ s) (hi : i ∈ tiles L s j) :
    ∀ x ∈ box L s j i, distInf geom L x (center L s j hL i) ≤ s := by
  intro x hx
  have hc := center_mem_box hL hs hi
  rw [box_product] at hx hc
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  obtain ⟨hc₁, hc₂⟩ := mem_product.mp hc
  exact max_le (coord_close geom hs hx₁ hc₁) (coord_close geom hs hx₂ hc₂)

/-- The enlarged neighborhood of a translated tile. -/
def Z (geom : Geometry) (L s j R : ℕ) (hL : 1 ≤ L) (i : Index) : Finset (Site L) :=
  supBall geom L (center L s j hL i) (2 * R * s)

/-- The bound also holds if the ball wraps around the torus or fills the grid. -/
theorem card_supBall_le (geom : Geometry) (c : Site L) (r : ℕ) :
    (supBall geom L c r).card ≤ (2 * r + 1) ^ 2 := by
  by_cases h : 2 * r + 1 ≤ L
  · obtain ⟨Q, hQ, hsub⟩ := exists_square_supBall_subset geom c h (Nat.lt_succ_self _)
    exact (card_le_card hsub).trans (hQ.card_le_sq h)
  · have hL : L ≤ 2 * r + 1 := by omega
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.pow_two]
    exact Nat.mul_le_mul hL hL

theorem Z_card_le (geom : Geometry) (L s j R : ℕ) (hL : 1 ≤ L) (i : Index) :
    (Z geom L s j R hL i).card ≤ (4 * R * s + 1) ^ 2 := by
  unfold Z
  have h := card_supBall_le geom (center L s j hL i) (2 * R * s)
  rwa [← Nat.mul_assoc, ← Nat.mul_assoc] at h

private theorem coord_triangle (geom : Geometry) (a b c : Fin L) :
    coordDist geom L a c ≤ coordDist geom L a b + coordDist geom L b c := by
  cases geom <;> simp only [coordDist] <;> omega

private theorem distInf_triangle (geom : Geometry) (x y z : Site L) :
    distInf geom L x z ≤ distInf geom L x y + distInf geom L y z := by
  exact max_le
    ((coord_triangle geom x.1 y.1 z.1).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((coord_triangle geom x.2 y.2 z.2).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

private theorem coord_comm (geom : Geometry) (a b : Fin L) :
    coordDist geom L a b = coordDist geom L b a := by
  cases geom <;> simp only [coordDist] <;> omega

private theorem distInf_comm (geom : Geometry) (x y : Site L) :
    distInf geom L x y = distInf geom L y x := by
  unfold distInf
  rw [coord_comm geom x.1, coord_comm geom x.2]

private theorem distInf_le_distL1 (geom : Geometry) (x y : Site L) :
    distInf geom L x y ≤ distL1 geom L x y := by
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- Every site outside the enlarged ball is far from the entire tile. -/
theorem box_far_of_notMem_Z (geom : Geometry) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hR : 1000 ≤ R) (hi : i ∈ tiles L s j) :
    ∀ x ∈ box L s j i, ∀ y ∉ Z geom L s j R hL i, 20 * s ≤ distL1 geom L x y := by
  intro x hx y hy
  have hfar : 2 * R * s < distInf geom L y (center L s j hL i) :=
    Nat.lt_of_not_ge (fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩))
  have htri := distInf_triangle geom y x (center L s j hL i)
  rw [distInf_comm geom y x] at htri
  have hbase := distInf_le_distL1 geom x y
  have hnear := box_distInf_le geom hL hs hi x hx
  have hradius := Nat.mul_le_mul_right s (show 21 ≤ 2 * R by omega)
  omega

/-! ## Coloring

Reserve a separate color for each of the first `m` strips. Beyond these strips
repeat a disjoint palette with period `m`. Distinct indices of the same color
then differ by at least `m`, and both lie at least `m` indices from zero.
The latter bound controls the distance across the periodic seam.
-/

/-- One strip color per coordinate, with the first period reserved for the seam. -/
def axisColor {m : ℕ} (hm : 0 < m) (a : ℕ) : Fin (2 * m) :=
  ⟨if a < m then a else m + a % m, by
    have := Nat.mod_lt a hm
    split <;> omega⟩

private theorem axisColor_gap {m a b : ℕ} {hm : 0 < m} (hab : a < b)
    (hc : axisColor hm a = axisColor hm b) : m ≤ a ∧ a + m ≤ b := by
  have he := congrArg Fin.val hc
  simp only [axisColor] at he
  by_cases ha : a < m
  · rw [ite_eq_left ha] at he
    split at he <;> omega
  have hb : ¬ b < m := by omega
  rw [ite_eq_right ha, ite_eq_right hb] at he
  have h₁ := Nat.mod_add_div a m
  have h₂ := Nat.mod_add_div b m
  have hdiv : a / m + 1 ≤ b / m := by
    by_contra h
    have := Nat.mul_le_mul_left m (show b / m ≤ a / m by omega)
    omega
  have hmul := Nat.mul_le_mul_left m hdiv
  rw [Nat.mul_succ] at hmul
  omega

private theorem coord_gap_of_lt (geom : Geometry) (hs : 1 ≤ s) (hj : j < s)
    {m a b : ℕ} {hm : 0 < m} {x y : Fin L} (hx : x ∈ strip L s j a)
    (hy : y ∈ strip L s j b) (hab : a < b) (hc : axisColor hm a = axisColor hm b) :
    m * s ≤ coordDist geom L x y + s := by
  obtain ⟨ha, hgap⟩ := axisColor_gap hab hc
  have hx' := (div_bounds hs).mp (mem_filter.mp hx).2
  have hy' := (div_bounds hs).mp (mem_filter.mp hy).2
  have hseam := Nat.mul_le_mul_right s ha
  have hsep := Nat.mul_le_mul_right s hgap
  rw [Nat.add_mul] at hsep
  cases geom <;> simp only [coordDist] <;> omega

private theorem coord_gap (geom : Geometry) (hs : 1 ≤ s) (hj : j < s)
    {m a b : ℕ} {hm : 0 < m} {x y : Fin L} (hx : x ∈ strip L s j a)
    (hy : y ∈ strip L s j b) (hab : a ≠ b) (hc : axisColor hm a = axisColor hm b) :
    m * s ≤ coordDist geom L x y + s := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact coord_gap_of_lt geom hs hj hx hy h hc
  · rw [coord_comm]
    exact coord_gap_of_lt geom hs hj hy hx h hc.symm

/-- The palette size is uniform in the grid, translation and tile width. -/
def colorCount (R : ℕ) : ℕ := (2 * (4 * R + 8)) * (2 * (4 * R + 8))

theorem colorCount_pos (R : ℕ) : 0 < colorCount R :=
  Nat.mul_pos (by omega) (by omega)

/-- Pair the two strip colors, using the same coloring for all grid sizes and translations. -/
def color (R : ℕ) (i : Index) : Fin (colorCount R) :=
  finProdFinEquiv (axisColor (show 0 < 4 * R + 8 by omega) i.1,
    axisColor (show 0 < 4 * R + 8 by omega) i.2)

private theorem center_gap (geom : Geometry) (hL : 1 ≤ L) (hs : 1 ≤ s) (hj : j < s)
    (hi : i ∈ tiles L s j) (hk : k ∈ tiles L s j) (hne : i ≠ k) (hc : color R i = color R k) :
    (4 * R + 8) * s ≤ distInf geom L (center L s j hL i) (center L s j hL k) + s := by
  have hi' := center_mem_box hL hs hi
  have hk' := center_mem_box hL hs hk
  rw [box_product] at hi' hk'
  obtain ⟨hi₁, hi₂⟩ := mem_product.mp hi'
  obtain ⟨hk₁, hk₂⟩ := mem_product.mp hk'
  unfold color at hc
  have he := finProdFinEquiv.injective hc
  have hm : 0 < 4 * R + 8 := by omega
  by_cases h : i.1 = k.1
  · have h' : i.2 ≠ k.2 := fun e => hne (Prod.ext h e)
    exact (coord_gap (hm := hm) geom hs hj hi₂ hk₂ h' (congrArg Prod.snd he)).trans
      (Nat.add_le_add_right (le_max_right _ _) _)
  · exact (coord_gap (hm := hm) geom hs hj hi₁ hk₁ h (congrArg Prod.fst he)).trans
      (Nat.add_le_add_right (le_max_left _ _) _)

/-- Equal-colored distinct tiles have graph-distance at least `s` between their balls. -/
theorem Z_separated (geom : Geometry) (hL : 1 ≤ L) (hs : 1 ≤ s) (hj : j < s)
    (hi : i ∈ tiles L s j) (hk : k ∈ tiles L s j) (hne : i ≠ k) (hc : color R i = color R k) :
    SetsDistL1Ge geom L (Z geom L s j R hL i) (Z geom L s j R hL k) s := by
  intro x hx y hy
  have hx' : distInf geom L x (center L s j hL i) ≤ 2 * R * s := (mem_filter.mp hx).2
  have hy' : distInf geom L y (center L s j hL k) ≤ 2 * R * s := (mem_filter.mp hy).2
  have h₁ := distInf_triangle geom (center L s j hL i) x (center L s j hL k)
  rw [distInf_comm geom _ x] at h₁
  have h₂ := distInf_triangle geom x y (center L s j hL k)
  have hxy := distInf_le_distL1 geom x y
  have hgap := center_gap geom hL hs hj hi hk hne hc
  rw [Nat.add_mul, Nat.mul_assoc] at hgap
  rw [Nat.mul_assoc] at hx' hy'
  omega

theorem exists_coloring (R : ℕ) :
    ∃ K : ℕ, ∀ (geom : Geometry) (L s j : ℕ) (hL : 1 ≤ L), 1 ≤ s → j < s →
      ∃ c : Index → Fin K, ∀ i ∈ tiles L s j, ∀ k ∈ tiles L s j, i ≠ k → c i = c k →
        SetsDistL1Ge geom L (Z geom L s j R hL i) (Z geom L s j R hL k) s := by
  refine ⟨colorCount R, ?_⟩
  intro geom L s j hL hs hj
  exact ⟨color R, fun _ hi _ hk => Z_separated geom hL hs hj hi hk⟩

end QuantumStorageAreaLaw.Tiles
