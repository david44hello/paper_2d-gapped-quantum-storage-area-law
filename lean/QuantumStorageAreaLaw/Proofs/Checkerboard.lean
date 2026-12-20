-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Defs.Lattice

/-!
# Proof of Lemma 4.4 (Checkerboard partition and separation)

Constructs the explicit checkerboard `IntervalPartition` on both the open square grid
and the periodic torus for $102 \ell \le L$, bounds the cell count and corner-buffer size,
and proves the same-color separation $\operatorname{dist}_\infty(x, \bar{X}') \ge \max(s_*, d(x))$.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

private lemma natAbs_sub_eq (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = if b ≤ a then a - b else b - a := by
  split_ifs with h
  · have : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
    rw [this, Int.natAbs_natCast]
  · have : (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) := by omega
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]

private lemma card_coordBall_le (geom : Geometry) (L s : ℕ) (v : Fin L) :
    (Finset.univ.filter (fun x : Fin L => coordDist geom L x v ≤ s)).card ≤ 2 * s + 1 := by
  by_cases hL : L = 0
  · subst hL; simp
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  have hcov : Finset.univ.filter (fun x : Fin L => coordDist geom L x v ≤ s) ⊆
      (Finset.range (s + 1)).image (fun d => (⟨(v.val + d) % L, Nat.mod_lt _ hLpos⟩ : Fin L)) ∪
      (Finset.range s).image (fun d => (⟨(v.val + L - (d + 1) % L) % L, Nat.mod_lt _ hLpos⟩ : Fin L)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    have hxL := x.isLt
    have hvL := v.isLt
    set d := Int.natAbs ((x.val : ℤ) - (v.val : ℤ))
    have hd_def : d = if v.val ≤ x.val then x.val - v.val else v.val - x.val := natAbs_sub_eq x.val v.val
    have hcase : d ≤ s ∨ (geom = .torus ∧ L - d ≤ s) := by
      cases geom <;> simp only [coordDist, min_le_iff] at hx
      · exact Or.inl hx
      · exact hx.imp id (fun h => ⟨rfl, h⟩)
    rcases hcase with hds | ⟨_, hLds⟩
    · by_cases hxv : v.val ≤ x.val
      · left
        refine ⟨x.val - v.val, by simp [hxv] at hd_def; omega, Fin.ext ?_⟩
        dsimp only
        have : v.val + (x.val - v.val) = x.val := by omega
        rw [this, Nat.mod_eq_of_lt hxL]
      · right
        refine ⟨v.val - x.val - 1, by simp [hxv] at hd_def; omega, Fin.ext ?_⟩
        dsimp only
        have h1 : v.val - x.val - 1 + 1 = v.val - x.val := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega : v.val - x.val < L)]
        have h2 : v.val + L - (v.val - x.val) = x.val + L := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hxL]
    · by_cases hxv : v.val ≤ x.val
      · simp [hxv] at hd_def
        by_cases hxv_eq : x.val = v.val
        · left
          refine ⟨0, by omega, Fin.ext ?_⟩
          dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt hvL, hxv_eq]
        · right
          refine ⟨L - d - 1, by omega, Fin.ext ?_⟩
          dsimp only
          have h1 : L - d - 1 + 1 = L - d := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega : L - d < L)]
          have h2 : v.val + L - (L - d) = x.val := by omega
          rw [h2, Nat.mod_eq_of_lt hxL]
      · simp [hxv] at hd_def
        left
        refine ⟨L - d, by omega, Fin.ext ?_⟩
        dsimp only
        have h2 : v.val + (L - d) = x.val + L := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hxL]
  calc (Finset.univ.filter (fun x : Fin L => coordDist geom L x v ≤ s)).card
      ≤ ((Finset.range (s + 1)).image _ ∪ (Finset.range s).image _).card :=
        Finset.card_le_card hcov
    _ ≤ ((Finset.range (s + 1)).image _).card + ((Finset.range s).image _).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.range (s + 1)).card + (Finset.range s).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * s + 1 := by simp; omega

private lemma card_supBall_le (geom : Geometry) (L s : ℕ) (v : Site L) :
    (supBall geom L v s).card ≤ (2 * s + 1) ^ 2 := by
  have hsub : supBall geom L v s ⊆
      (Finset.univ.filter (fun a : Fin L => coordDist geom L a v.1 ≤ s)) ×ˢ
      (Finset.univ.filter (fun b : Fin L => coordDist geom L b v.2 ≤ s)) := by
    intro x hx
    simp only [supBall, Finset.mem_filter, Finset.mem_univ, true_and, distInf, max_le_iff] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  calc (supBall geom L v s).card
      ≤ _ := Finset.card_le_card hsub
    _ = _ * _ := Finset.card_product _ _
    _ ≤ (2 * s + 1) * (2 * s + 1) :=
        Nat.mul_le_mul (card_coordBall_le geom L s v.1) (card_coordBall_le geom L s v.2)
    _ = (2 * s + 1) ^ 2 := by ring

private lemma cellCorners_card_le {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) (a b : Fin P.k) :
    (P.cellCorners a b).card ≤ 4 := by
  have hsub : P.cellCorners a b ⊆
      (Finset.univ.filter (fun x : Fin L => x.val = P.starts a ∨ x.val + 1 = P.starts a + P.lens a)) ×ˢ
      (Finset.univ.filter (fun y : Fin L => y.val = P.starts b ∨ y.val + 1 = P.starts b + P.lens b)) := by
    intro x hx
    simp only [IntervalPartition.cellCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  have hcard1 : ∀ c : Fin P.k,
      (Finset.univ.filter (fun x : Fin L => x.val = P.starts c ∨ x.val + 1 = P.starts c + P.lens c)).card ≤ 2 := by
    intro c
    have hsplit : Finset.univ.filter (fun x : Fin L => x.val = P.starts c ∨ x.val + 1 = P.starts c + P.lens c) =
        Finset.univ.filter (fun x : Fin L => x.val = P.starts c) ∪
        Finset.univ.filter (fun x : Fin L => x.val + 1 = P.starts c + P.lens c) := by
      ext x; simp
    rw [hsplit]
    have hle1 : (Finset.univ.filter (fun x : Fin L => x.val = P.starts c)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun x hx y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact Fin.ext (hx.trans hy.symm))
    have hle2 : (Finset.univ.filter (fun x : Fin L => x.val + 1 = P.starts c + P.lens c)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun x hx y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact Fin.ext (by omega))
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hle1 hle2)
  calc (P.cellCorners a b).card
      ≤ _ := Finset.card_le_card hsub
    _ = _ * _ := Finset.card_product _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul (hcard1 a) (hcard1 b)
    _ = 4 := by norm_num

private lemma starts_mono {geom : Geometry} {L l : ℕ} (P : IntervalPartition geom L l) :
    ∀ i j : Fin P.k, i.val ≤ j.val →
      P.starts i + (j.val - i.val) * l ≤ P.starts j := by
  intro i j hij
  have hrec : ∀ d : ℕ, ∀ (hi : i.val + d < P.k),
      P.starts i + d * l ≤ P.starts ⟨i.val + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hi
      have hi' : i.val + d < P.k := Nat.lt_of_succ_lt hi
      have h1 := ih hi'
      have h2 := P.step (i.val + d) hi
      have h3 := P.len_ge ⟨i.val + d, hi'⟩
      have h4 : (d + 1) * l = d * l + l := by ring
      have heq_idx : (⟨i.val + d + 1, hi⟩ : Fin P.k) = ⟨i.val + (d + 1), hi⟩ := Fin.ext (by ring)
      rw [← heq_idx]; omega
  have hlt : i.val + (j.val - i.val) < P.k := by have := j.isLt; omega
  have h := hrec (j.val - i.val) hlt
  have heq : (⟨i.val + (j.val - i.val), hlt⟩ : Fin P.k) = j := Fin.ext (by dsimp; omega)
  rwa [heq] at h

private lemma starts_add_len_le_L {geom : Geometry} {L l : ℕ} (P : IntervalPartition geom L l)
    (i : Fin P.k) : P.starts i + P.lens i ≤ L := by
  have hiL := i.isLt
  by_cases hlast : i.val + 1 = P.k
  · have heq : i = ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [heq, P.total]
  · have hlt : i.val + 1 < P.k := by omega
    have hstep := P.step i.val hlt
    have hm := starts_mono P ⟨i.val + 1, hlt⟩ ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ (by dsimp; omega)
    have htot := P.total
    have hi_eq : (⟨i.val, Nat.lt_of_succ_lt hlt⟩ : Fin P.k) = i := Fin.ext rfl
    rw [hi_eq] at hstep
    omega

private lemma starts_lt_of_lt {geom : Geometry} {L l : ℕ} (P : IntervalPartition geom L l)
    (i j : Fin P.k) (hij : i.val < j.val) :
    P.starts i + P.lens i ≤ P.starts j := by
  have hjL := j.isLt
  have hlt : i.val + 1 < P.k := by omega
  have hstep := P.step i.val hlt
  have hi_eq : (⟨i.val, Nat.lt_of_succ_lt hlt⟩ : Fin P.k) = i := Fin.ext rfl
  rw [hi_eq] at hstep
  have hm := starts_mono P ⟨i.val + 1, hlt⟩ j (by dsimp; omega)
  omega

private lemma starts_gap_two {geom : Geometry} {L l : ℕ} (P : IntervalPartition geom L l)
    (i j : Fin P.k) (hij : i.val + 2 ≤ j.val) :
    P.starts i + P.lens i + l ≤ P.starts j := by
  have hjL := j.isLt
  have hlt : i.val + 1 < P.k := by omega
  have hstep := P.step i.val hlt
  have hi_eq : (⟨i.val, Nat.lt_of_succ_lt hlt⟩ : Fin P.k) = i := Fin.ext rfl
  rw [hi_eq] at hstep
  have hm := starts_mono P ⟨i.val + 1, hlt⟩ j (by dsimp; omega)
  have hge : 1 ≤ j.val - (i.val + 1) := by omega
  have hmul : l ≤ (j.val - (i.val + 1)) * l := by
    calc l = 1 * l := (one_mul l).symm
      _ ≤ (j.val - (i.val + 1)) * l := Nat.mul_le_mul_right l hge
  dsimp at hm
  omega

private lemma coordDist_ge_l_of_nonadj {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l)
    (a a' : Fin P.k)
    (hne : a ≠ a')
    (h1 : a'.val ≠ a.val + 1)
    (h2 : a.val ≠ a'.val + 1)
    (h3 : geom = .torus → ¬(a.val = 0 ∧ a'.val + 1 = P.k))
    (h4 : geom = .torus → ¬(a'.val = 0 ∧ a.val + 1 = P.k))
    (x y : Fin L) (hx : x ∈ P.interval a) (hy : y ∈ P.interval a') :
    l ≤ coordDist geom L x y := by
  simp only [IntervalPartition.interval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have haL := a.isLt; have ha'L := a'.isLt; have hxL := x.isLt; have hyL := y.isLt
  have hval_ne : a.val ≠ a'.val := fun h => hne (Fin.ext h)
  have hd_eq := natAbs_sub_eq x.val y.val
  have hd_ge : l + 1 ≤ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
    rw [hd_eq]
    by_cases hlt : a.val < a'.val
    · have hgap := starts_gap_two P a a' (by omega)
      split_ifs <;> omega
    · have hgap := starts_gap_two P a' a (by omega)
      split_ifs <;> omega
  cases geom with
  | openGrid =>
    simp only [coordDist]; omega
  | torus =>
    simp only [coordDist, le_min_iff]
    refine ⟨by omega, ?_⟩
    rw [hd_eq]
    by_cases hlt : a.val < a'.val
    · have hgap := starts_lt_of_lt P a a' hlt
      have hnotwrap := h3 rfl
      have htot := P.total
      by_cases ha0 : a.val = 0
      · have h_end := starts_lt_of_lt P a' ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ (by dsimp; omega)
        have hlast := P.len_ge ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩
        split_ifs <;> omega
      · have h0 := starts_lt_of_lt P ⟨0, P.k_pos⟩ a (by dsimp; omega)
        have hlen0 := P.len_ge ⟨0, P.k_pos⟩
        have hs0 := P.start_zero
        have hleL := starts_add_len_le_L P a'
        split_ifs <;> omega
    · have hgap := starts_lt_of_lt P a' a (by omega)
      have hnotwrap := h4 rfl
      have htot := P.total
      by_cases ha'0 : a'.val = 0
      · have h_end := starts_lt_of_lt P a ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ (by dsimp; omega)
        have hlast := P.len_ge ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩
        split_ifs <;> omega
      · have h0 := starts_lt_of_lt P ⟨0, P.k_pos⟩ a' (by dsimp; omega)
        have hlen0 := P.len_ge ⟨0, P.k_pos⟩
        have hs0 := P.start_zero
        have hleL := starts_add_len_le_L P a
        split_ifs <;> omega

private lemma adj_endpoint_sep' {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) (hl : 2 ≤ l) (hk10 : 10 ≤ P.k)
    (a a' : Fin P.k)
    (hadj : a'.val = a.val + 1 ∨ a.val = a'.val + 1 ∨
      (geom = .torus ∧ a.val = 0 ∧ a'.val + 1 = P.k) ∨
      (geom = .torus ∧ a'.val = 0 ∧ a.val + 1 = P.k)) :
    ∃ ea : Fin L,
      (ea.val = P.starts a ∨ ea.val + 1 = P.starts a + P.lens a) ∧
      ∀ x ∈ P.interval a, ∀ y ∈ P.interval a',
        coordDist geom L x ea + 1 ≤ coordDist geom L x y := by
  have haL := a.isLt; have ha'L := a'.isLt
  have hleL := starts_add_len_le_L P a
  have hlena := P.len_ge a
  have hlena_le := P.len_le a
  have hlena'_le := P.len_le a'
  have hL_ge : 10 * l ≤ L := by
    have h0 := starts_mono P ⟨0, P.k_pos⟩ ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ (by dsimp; omega)
    dsimp at h0
    have htot := P.total
    have hlast := P.len_ge ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩
    have hs0 := P.start_zero
    have hmul : 9 * l ≤ (P.k - 1 - 0) * l := Nat.mul_le_mul_right l (by omega)
    have hs_last : P.starts ⟨0, P.k_pos⟩ + (P.k - 1 - 0) * l ≤ P.starts ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ := h0
    omega
  rcases hadj with h1 | h2 | ⟨hgeom, ha0, ha'last⟩ | ⟨hgeom, ha'0, halast⟩
  · refine ⟨⟨P.starts a + P.lens a - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
    intro x hx y hy
    simp only [IntervalPartition.interval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hstep := P.step a.val (by omega : a.val + 1 < P.k)
    have ha'_eq : (⟨a.val + 1, by omega⟩ : Fin P.k) = a' := Fin.ext (by dsimp; omega)
    have ha_eq : (⟨a.val, by omega⟩ : Fin P.k) = a := Fin.ext rfl
    rw [ha'_eq, ha_eq] at hstep
    have hxy := natAbs_sub_eq x.val y.val
    have hxe := natAbs_sub_eq x.val (P.starts a + P.lens a - 1)
    cases geom <;> simp only [coordDist, hxy, hxe] <;> split_ifs <;> omega
  · refine ⟨⟨P.starts a, by omega⟩, Or.inl rfl, ?_⟩
    intro x hx y hy
    simp only [IntervalPartition.interval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hstep := P.step a'.val (by omega : a'.val + 1 < P.k)
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin P.k) = a := Fin.ext (by dsimp; omega)
    have ha'_eq : (⟨a'.val, by omega⟩ : Fin P.k) = a' := Fin.ext rfl
    rw [ha_eq, ha'_eq] at hstep
    have hxy := natAbs_sub_eq x.val y.val
    have hxe := natAbs_sub_eq x.val (P.starts a)
    cases geom <;> simp only [coordDist, hxy, hxe] <;> split_ifs <;> omega
  · subst hgeom
    refine ⟨⟨P.starts a, by omega⟩, Or.inl rfl, ?_⟩
    intro x hx y hy
    simp only [IntervalPartition.interval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have ha_eq : a = ⟨0, P.k_pos⟩ := Fin.ext ha0
    have ha'_eq : a' = ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    have hs0 : P.starts a = 0 := by rw [ha_eq, P.start_zero]
    have htot : P.starts a' + P.lens a' = L := by rw [ha'_eq, P.total]
    have hxy := natAbs_sub_eq x.val y.val
    have hxe := natAbs_sub_eq x.val (P.starts a)
    simp only [coordDist, hxy, hxe]
    split_ifs <;> omega
  · subst hgeom
    refine ⟨⟨P.starts a + P.lens a - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
    intro x hx y hy
    simp only [IntervalPartition.interval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have ha'_eq : a' = ⟨0, P.k_pos⟩ := Fin.ext ha'0
    have ha_eq : a = ⟨P.k - 1, Nat.sub_lt P.k_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    have hs0 : P.starts a' = 0 := by rw [ha'_eq, P.start_zero]
    have htot : P.starts a + P.lens a = L := by rw [ha_eq, P.total]
    have hxy := natAbs_sub_eq x.val y.val
    have hxe := natAbs_sub_eq x.val (P.starts a + P.lens a - 1)
    simp only [coordDist, hxy, hxe]
    split_ifs <;> omega

theorem lem_4_4_checkerboard_separation_proof
    (geom : Geometry) (L l sStar : ℕ)
    (hl : 2 ≤ l) (_hs : 1 ≤ sStar) (hsl : sStar < l) (hL : 102 * l ≤ L) :
    ∃ P : IntervalPartition geom L l,
      ((P.k * P.k : ℕ) : ℝ) ≤ 4 * ((L : ℝ) / (l : ℝ)) ^ 2 ∧
      (P.cornerBuffer sStar).card ≤
        4 * (P.k * P.k) * (2 * sStar + 1) ^ 2 ∧
      ∀ (a b a' b' : Fin P.k),
        cellIsBlack a b = cellIsBlack a' b' →
        (a, b) ≠ (a', b') →
        ∀ x ∈ P.cell a b,
          x ∉ P.cornerBuffer sStar →
          ∀ y ∈ P.cell a' b',
            max sStar (P.cellCornerDist a b x) ≤
              distInf geom L x y := by
  let m : ℕ := L / (2 * l)
  have hm_ge : 51 ≤ m := by
    dsimp [m]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * l)).mpr (by omega)
  let k : ℕ := 2 * m
  have hk_ge : 102 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  have hkl_le : k * l ≤ L := by
    have h1 : m * (2 * l) ≤ L := Nat.div_mul_le_self L (2 * l)
    have h2 : k * l = m * (2 * l) := by dsimp [k]; ring
    omega
  have hL_lt : L < (k + 2) * l := by
    have h1 : L < (m + 1) * (2 * l) := by
      have hdiv := Nat.div_add_mod L (2 * l)
      have hmod := Nat.mod_lt L (by omega : 0 < 2 * l)
      have hmul : (m + 1) * (2 * l) = 2 * l * m + 2 * l := by ring
      dsimp only [m] at hmul ⊢
      omega
    have h2 : (k + 2) * l = (m + 1) * (2 * l) := by dsimp [k]; ring
    omega
  let q : ℕ := L / k
  let r : ℕ := L % k
  have hqr : k * q + r = L := Nat.div_add_mod L k
  have hr_lt : r < k := Nat.mod_lt L hk_pos
  have hq_ge : l ≤ q := (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [Nat.mul_comm]; exact hkl_le)
  have hq_le : q + 1 ≤ 2 * l := by
    by_contra h
    have hq2l : 2 * l ≤ q := by omega
    have hle : k * (2 * l) ≤ L := by
      calc k * (2 * l) ≤ k * q := Nat.mul_le_mul_left k hq2l
        _ ≤ k * q + r := Nat.le_add_right _ _
        _ = L := hqr
    nlinarith
  let P : IntervalPartition geom L l := {
    k := k
    k_pos := hk_pos
    even_torus := fun _ => by dsimp [k]; omega
    starts := fun i => i.val * q + min i.val r
    lens := fun i => if i.val < r then q + 1 else q
    start_zero := by simp
    step := fun i hi => by
      simp only
      split_ifs with h
      · have h1 : min i r = i := Nat.min_eq_left (Nat.le_of_lt h)
        have h2 : min (i + 1) r = i + 1 := Nat.min_eq_left h
        rw [h1, h2]; ring
      · have h1 : min i r = r := Nat.min_eq_right (Nat.le_of_not_lt h)
        have h2 : min (i + 1) r = r := Nat.min_eq_right (by omega)
        rw [h1, h2]; ring
    total := by
      simp only
      have hnot : ¬ (k - 1 < r) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
      have h1 : min (k - 1) r = r := Nat.min_eq_right (by omega)
      rw [h1]
      have hkm1 : (k - 1) * q + q = k * q := by
        have hk1 : 1 ≤ k := hk_pos
        calc (k - 1) * q + q = (k - 1 + 1) * q := by ring
          _ = k * q := by rw [Nat.sub_add_cancel hk1]
      omega
    len_ge := fun i => by split_ifs <;> omega
    len_le := fun i => by split_ifs <;> omega
  }
  refine ⟨P, ?_, ?_, ?_⟩
  · have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    have hk_le_real : (P.k : ℝ) ≤ (L : ℝ) / (l : ℝ) := by
      rw [le_div_iff₀ hl_pos]
      exact_mod_cast hkl_le
    have hnn : (0 : ℝ) ≤ (P.k : ℝ) := Nat.cast_nonneg _
    have hsq : ((P.k * P.k : ℕ) : ℝ) ≤ ((L : ℝ) / (l : ℝ)) ^ 2 := by
      push_cast
      nlinarith
    have hnn2 : (0 : ℝ) ≤ ((L : ℝ) / (l : ℝ)) ^ 2 := by positivity
    linarith
  · have hT_sub : P.cornerBuffer sStar ⊆ P.allCorners.biUnion (fun v => supBall geom L v sStar) := by
      intro x hx
      simp only [IntervalPartition.cornerBuffer, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨v, hv, hdist⟩
      exact Finset.mem_biUnion.mpr ⟨v, hv, by simp [supBall, hdist]⟩
    have hcard_all : P.allCorners.card ≤ 4 * (P.k * P.k) := by
      calc P.allCorners.card
          ≤ ∑ ab : Fin P.k × Fin P.k, (P.cellCorners ab.1 ab.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _ab : Fin P.k × Fin P.k, 4 := Finset.sum_le_sum (fun ab _ => cellCorners_card_le P ab.1 ab.2)
        _ = 4 * (P.k * P.k) := by simp [Fintype.card_prod]; ring
    calc (P.cornerBuffer sStar).card
        ≤ (P.allCorners.biUnion (fun v => supBall geom L v sStar)).card := Finset.card_le_card hT_sub
      _ ≤ ∑ v ∈ P.allCorners, (supBall geom L v sStar).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ P.allCorners, (2 * sStar + 1) ^ 2 :=
          Finset.sum_le_sum (fun v _ => card_supBall_le geom L sStar v)
      _ = P.allCorners.card * (2 * sStar + 1) ^ 2 := by simp
      _ ≤ 4 * (P.k * P.k) * (2 * sStar + 1) ^ 2 := Nat.mul_le_mul_right _ hcard_all
  · intro a b a' b' hcol hne x hx hxT y hy
    have hx1 : x.1 ∈ P.interval a := (Finset.mem_product.mp hx).1
    have hx2 : x.2 ∈ P.interval b := (Finset.mem_product.mp hx).2
    have hy1 : y.1 ∈ P.interval a' := (Finset.mem_product.mp hy).1
    have hy2 : y.2 ∈ P.interval b' := (Finset.mem_product.mp hy).2
    have hcol_mod : (a.val + b.val) % 2 = (a'.val + b'.val) % 2 := by
      simp only [cellIsBlack] at hcol
      by_cases h1 : (a.val + b.val) % 2 = 0 <;> simp [h1] at hcol <;> omega
    have hk_even : P.k % 2 = 0 := by dsimp [P, k]; omega
    let adj (u v : Fin P.k) : Prop :=
      v.val = u.val + 1 ∨ u.val = v.val + 1 ∨
      (geom = .torus ∧ u.val = 0 ∧ v.val + 1 = P.k) ∨
      (geom = .torus ∧ v.val = 0 ∧ u.val + 1 = P.k)
    have h_parity_adj : ∀ u v : Fin P.k, adj u v → (u.val + v.val) % 2 = 1 := by
      intro u v huv
      rcases huv with h | h | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
    have hcd_le_l : P.cellCornerDist a b x ≤ l := by
      unfold IntervalPartition.cellCornerDist
      exact (Finset.fold_min_le (b := l) (c := l)).mpr (Or.inl le_rfl)
    by_cases ha_eq : a = a'
    · subst ha_eq
      have hb_ne : b ≠ b' := fun h => hne (by rw [h])
      have hnb : ¬ adj b b' := fun h => by
        have := h_parity_adj b b' h; omega
      have hsep := coordDist_ge_l_of_nonadj P b b' hb_ne
        (fun h => hnb (Or.inl h))
        (fun h => hnb (Or.inr (Or.inl h)))
        (fun hg ⟨h1, h2⟩ => hnb (Or.inr (Or.inr (Or.inl ⟨hg, h1, h2⟩))))
        (fun hg ⟨h1, h2⟩ => hnb (Or.inr (Or.inr (Or.inr ⟨hg, h1, h2⟩))))
        x.2 y.2 hx2 hy2
      have hinf : l ≤ distInf geom L x y := le_trans hsep (le_max_right _ _)
      exact max_le (le_trans (Nat.le_of_lt hsl) hinf) (le_trans hcd_le_l hinf)
    · by_cases hb_eq : b = b'
      · subst hb_eq
        have hna : ¬ adj a a' := fun h => by
          have := h_parity_adj a a' h; omega
        have hsep := coordDist_ge_l_of_nonadj P a a' ha_eq
          (fun h => hna (Or.inl h))
          (fun h => hna (Or.inr (Or.inl h)))
          (fun hg ⟨h1, h2⟩ => hna (Or.inr (Or.inr (Or.inl ⟨hg, h1, h2⟩))))
          (fun hg ⟨h1, h2⟩ => hna (Or.inr (Or.inr (Or.inr ⟨hg, h1, h2⟩))))
          x.1 y.1 hx1 hy1
        have hinf : l ≤ distInf geom L x y := le_trans hsep (le_max_left _ _)
        exact max_le (le_trans (Nat.le_of_lt hsl) hinf) (le_trans hcd_le_l hinf)
      · by_cases ha_adj : adj a a'
        · by_cases hb_adj : adj b b'
          · obtain ⟨ea, hea_end, hea_sep⟩ := adj_endpoint_sep' P hl (by dsimp [P]; omega) a a' ha_adj
            obtain ⟨eb, heb_end, heb_sep⟩ := adj_endpoint_sep' P hl (by dsimp [P]; omega) b b' hb_adj
            let v : Site L := (ea, eb)
            have hv_corner : v ∈ P.cellCorners a b := by
              simp only [IntervalPartition.cellCorners, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hea_end, heb_end⟩
            have hv_all : v ∈ P.allCorners :=
              Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _, hv_corner⟩
            have hxv_gt : sStar < distInf geom L x v := by
              by_contra hle
              apply hxT
              simp only [IntervalPartition.cornerBuffer, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨v, hv_all, Nat.le_of_not_lt hle⟩
            have hcd_le_v : P.cellCornerDist a b x ≤ distInf geom L x v := by
              unfold IntervalPartition.cellCornerDist
              exact (Finset.fold_min_le (b := l) (c := distInf geom L x v)).mpr (Or.inr ⟨v, hv_corner, le_rfl⟩)
            have h1 := hea_sep x.1 hx1 y.1 hy1
            have h2 := heb_sep x.2 hx2 y.2 hy2
            have hxy_ge : distInf geom L x v + 1 ≤ distInf geom L x y := by
              unfold distInf
              dsimp only [v]
              omega
            exact max_le (by omega) (by omega)
          · have hsep := coordDist_ge_l_of_nonadj P b b' hb_eq
              (fun h => hb_adj (Or.inl h))
              (fun h => hb_adj (Or.inr (Or.inl h)))
              (fun hg ⟨h1, h2⟩ => hb_adj (Or.inr (Or.inr (Or.inl ⟨hg, h1, h2⟩))))
              (fun hg ⟨h1, h2⟩ => hb_adj (Or.inr (Or.inr (Or.inr ⟨hg, h1, h2⟩))))
              x.2 y.2 hx2 hy2
            have hinf : l ≤ distInf geom L x y := le_trans hsep (le_max_right _ _)
            exact max_le (le_trans (Nat.le_of_lt hsl) hinf) (le_trans hcd_le_l hinf)
        · have hsep := coordDist_ge_l_of_nonadj P a a' ha_eq
            (fun h => ha_adj (Or.inl h))
            (fun h => ha_adj (Or.inr (Or.inl h)))
            (fun hg ⟨h1, h2⟩ => ha_adj (Or.inr (Or.inr (Or.inl ⟨hg, h1, h2⟩))))
            (fun hg ⟨h1, h2⟩ => ha_adj (Or.inr (Or.inr (Or.inr ⟨hg, h1, h2⟩))))
            x.1 y.1 hx1 hy1
          have hinf : l ≤ distInf geom L x y := le_trans hsep (le_max_left _ _)
          exact max_le (le_trans (Nat.le_of_lt hsl) hinf) (le_trans hcd_le_l hinf)

end QuantumStorageAreaLaw
