-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Lattice

/-! Covering checkerboard cells by balls and enclosing balls in lattice squares. -/

public section

namespace QuantumStorageAreaLaw

open Finset

variable {geom : Geometry} {L l R r : ℕ}

private theorem card_le_of_offsets (I : Finset (Fin L)) (f : ℕ → ℕ)
    (h : ∀ x ∈ I, ∃ k < R, x.val = f k) : I.card ≤ R := by
  have hs : I.image Fin.val ⊆ (range R).image f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨k, hk, he⟩ := h x hx
    exact mem_image.mpr ⟨k, mem_range.mpr hk, he.symm⟩
  rw [← card_image_of_injective I Fin.val_injective]
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_range R))

private theorem card_le_of_bounds (I : Finset (Fin L)) (a : ℕ)
    (h : ∀ x ∈ I, a ≤ x.val ∧ x.val < a + R) : I.card ≤ R := by
  refine card_le_of_offsets I (fun k => a + k) ?_
  intro x hx
  obtain ⟨hl, hu⟩ := h x hx
  exact ⟨x.val - a, by omega, by omega⟩

private theorem interval_card_le {I : Finset (Fin L)} (hI : IsInterval geom L R I) :
    I.card ≤ R := by
  cases geom with
  | openGrid =>
    obtain ⟨a, _, rfl⟩ := hI
    exact card_le_of_bounds _ a fun _ hx => (mem_filter.mp hx).2
  | torus =>
    obtain ⟨a, _, rfl⟩ := hI
    exact card_le_of_offsets _ (fun k => (a + k) % L) fun _ hx => (mem_filter.mp hx).2

/-- A square contains at most the product of its side lengths, including across a seam. -/
theorem IsSquare.card_le_sq {Q : Finset (Site L)} (hQ : IsSquare geom L R Q) (_hR : R ≤ L) :
    Q.card ≤ R ^ 2 := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := hQ
  rw [card_product, Nat.pow_two]
  exact Nat.mul_le_mul (interval_card_le hI) (interval_card_le hJ)

private theorem exists_interval_of_radius (geom : Geometry) (c : Fin L) (hR : R ≤ L)
    (hr : 2 * r < R) :
    ∃ I, IsInterval geom L R I ∧ ∀ x : Fin L, coordDist geom L x c ≤ r → x ∈ I := by
  cases geom with
  | openGrid =>
    let a := min (c.val - r) (L - R)
    refine ⟨_, ⟨a, by omega, rfl⟩, ?_⟩
    intro x hx
    simp only [coordDist] at hx
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  | torus =>
    -- Center the lifted interval at c + L so its left endpoint is nonnegative.
    let a := c.val + L - r
    refine ⟨_, ⟨a, hR, rfl⟩, ?_⟩
    intro x hx
    simp only [coordDist] at hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have lift (y : ℕ) (hy : y % L = x.val) (hb : a ≤ y ∧ y ≤ a + 2 * r) :
        ∃ k < R, x.val = (a + k) % L := by
      refine ⟨y - a, by omega, ?_⟩
      rw [Nat.add_sub_of_le hb.1, hy]
    have hcases : (a ≤ x.val ∧ x.val ≤ a + 2 * r) ∨
        (a ≤ x.val + L ∧ x.val + L ≤ a + 2 * r) ∨
        (a ≤ x.val + L + L ∧ x.val + L + L ≤ a + 2 * r) := by omega
    rcases hcases with h | h | h
    · exact lift _ (Nat.mod_eq_of_lt x.isLt) h
    · exact lift (x.val + L) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]) h
    · exact lift (x.val + L + L)
        (by rw [Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]) h

/-- A closed sup-norm ball fits in a square whenever its coordinate width fits. -/
theorem exists_square_supBall_subset (geom : Geometry) (c : Site L) (hR : R ≤ L)
    (hr : 2 * r < R) :
    ∃ Q, IsSquare geom L R Q ∧ supBall geom L c r ⊆ Q := by
  obtain ⟨I, hI, hi⟩ := exists_interval_of_radius geom c.1 hR hr
  obtain ⟨J, hJ, hj⟩ := exists_interval_of_radius geom c.2 hR hr
  refine ⟨I ×ˢ J, ⟨I, J, hI, hJ, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp (mem_filter.mp hx).2
  exact mem_product.mpr ⟨hi _ hx₁, hj _ hx₂⟩

namespace IntervalPartition

variable (P : IntervalPartition geom L l)

private theorem exists_mem_interval (x : Fin L) : ∃ i, x ∈ P.interval i := by
  have cover (i : ℕ) (hi : i < P.k) :
      x.val < P.starts ⟨i, hi⟩ + P.lens ⟨i, hi⟩ → ∃ j, x ∈ P.interval j := by
    induction i with
    | zero =>
      intro hx
      exact ⟨⟨0, hi⟩, mem_filter.mpr ⟨mem_univ _, P.start_zero.le.trans (Nat.zero_le _), hx⟩⟩
    | succ i ih =>
      intro hx
      by_cases h : P.starts ⟨i + 1, hi⟩ ≤ x.val
      · exact ⟨⟨i + 1, hi⟩, mem_filter.mpr ⟨mem_univ _, h, hx⟩⟩
      · rw [P.step i hi] at h
        exact ih (Nat.lt_of_succ_lt hi) (Nat.lt_of_not_ge h)
  apply cover (P.k - 1) (Nat.sub_lt P.k_pos Nat.zero_lt_one)
  rw [P.total]
  exact x.isLt

/-- Every lattice site belongs to a checkerboard cell. -/
theorem exists_mem_cell (x : Site L) : ∃ a b, x ∈ P.cell a b := by
  obtain ⟨a, ha⟩ := P.exists_mem_interval x.1
  obtain ⟨b, hb⟩ := P.exists_mem_interval x.2
  exact ⟨a, b, mem_product.mpr ⟨ha, hb⟩⟩

private theorem interval_center (hl : 2 ≤ l) (i : Fin P.k) :
    ∃ c : Fin L, ∀ x ∈ P.interval i, coordDist geom L x c ≤ l := by
  have hL : 0 < L := by
    have h := P.len_ge ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩
    have ht := P.total
    omega
  refine ⟨⟨min (P.starts i + l) (L - 1), by omega⟩, ?_⟩
  intro x hx
  obtain ⟨hlo, hhi⟩ := (mem_filter.mp hx).2
  have hlen := P.len_le i
  cases geom <;> simp only [coordDist] <;> omega

/-- Each cell has a center within distance `l` of all its sites. The patch ball
around that center is contained in a square of side `R`. -/
theorem exists_cell_center_square {cPatch : ℕ} (hl : 2 ≤ l) (hR : R ≤ L)
    (hfit : 2 * cPatch * l + 4 < R) (a b : Fin P.k) :
    ∃ center : Site L, (∀ x ∈ P.cell a b, distInf geom L x center ≤ l) ∧
      ∃ Q, IsSquare geom L R Q ∧ supBall geom L center (cPatch * l) ⊆ Q := by
  obtain ⟨u, hu⟩ := P.interval_center hl a
  obtain ⟨v, hv⟩ := P.interval_center hl b
  refine ⟨(u, v), ?_, exists_square_supBall_subset geom (u, v) hR ?_⟩
  · intro x hx
    obtain ⟨ha, hb⟩ := mem_product.mp hx
    exact max_le (hu _ ha) (hv _ hb)
  · rw [Nat.mul_assoc] at hfit
    omega

/-- Both sides of the cell have length at most `2 * l`. -/
theorem cell_card_le (a b : Fin P.k) : (P.cell a b).card ≤ 4 * l ^ 2 := by
  have bound (i : Fin P.k) : (P.interval i).card ≤ 2 * l := by
    refine le_trans (card_le_of_bounds _ (P.starts i) ?_) (P.len_le i)
    exact fun _ hx => (mem_filter.mp hx).2
  rw [cell, card_product]
  refine (Nat.mul_le_mul (bound a) (bound b)).trans_eq ?_
  rw [Nat.pow_two, Nat.mul_mul_mul_comm]

/-- The initial value of the minimum truncates corner distance everywhere. -/
theorem cellCornerDist_le (a b : Fin P.k) (x : Site L) : P.cellCornerDist a b x ≤ l := by
  unfold cellCornerDist
  induction P.cellCorners a b using Finset.induction_on with
  | empty => exact le_rfl
  | @insert v s h ih =>
    rw [fold_insert h]
    exact (min_le_right _ _).trans ih

end IntervalPartition

end QuantumStorageAreaLaw
