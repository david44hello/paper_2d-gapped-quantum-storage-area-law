-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Proofs.MatrixCore

/-!
# Proof of Theorem 1.1(3) / Proposition 4.12 (Sharpness via planar surface-code patches)

Unconditional construction of a range-two, norm-one commuting-projector admissible Hamiltonian
on both the open $L \times L$ square grid and the periodic torus $(\mathbb{Z}/L\mathbb{Z})^2$
for all $q \ge 2$, $R \ge 1$, and $10 R \le L$, built from $N^2 = \lfloor L / (2R+3) \rfloor^2$
disjoint planar surface-code patches of side $2R+3$. Each patch encodes one exact logical
qubit with ground energy $0$, exact spectral gap $\Delta = 1$ (witnessed by an explicit
energy-$1$ eigenvector), exact erasure-correctability on every $R \times R$ square, and
$\log D = N^2 \log 2 \ge (\log 2 / 100)(L / R)^2$.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder

/-! ## Section 1: Commuting orthogonal projectors and spectral gap -/

private lemma isOrthProj_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : IsOrthProj A) : A.PosSemidef := by
  have h : Aᴴ * A = A := by rw [hA.1.eq, hA.2]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self A

private lemma isOrthProj_opNormLe_one {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : IsOrthProj A) : OpNormLe A 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  rw [one_pow, one_mul]
  have hsplit : v = A.mulVec v + (1 - A).mulVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have horth : vecInner (A.mulVec v) ((1 - A).mulVec v) = 0 := by
    rw [vecInner_mulVec_left, hA.1.eq, Matrix.mulVec_mulVec, mul_sub, mul_one, hA.2, sub_self,
        Matrix.zero_mulVec]
    simp [vecInner]
  have hnorm : vecNormSq v = vecNormSq (A.mulVec v) + vecNormSq ((1 - A).mulVec v) := by
    conv_lhs => rw [hsplit]
    rw [vecNormSq_add, horth]; simp
  linarith [vecNormSq_nonneg ((1 - A).mulVec v)]

private lemma isOrthProj_mul {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : IsOrthProj A) (hB : IsOrthProj B) (hc : A * B = B * A) :
    IsOrthProj (A * B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.1.eq, hB.1.eq, hc]
  · calc (A * B) * (A * B) = A * (B * A) * B := by simp only [Matrix.mul_assoc]
      _ = A * (A * B) * B := by rw [hc]
      _ = (A * A) * (B * B) := by simp only [Matrix.mul_assoc]
      _ = A * B := by rw [hA.2, hB.2]

private lemma commute_one_sub_right {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hc : A * B = B * A) : A * (1 - B) = (1 - B) * A := by
  rw [mul_sub, sub_mul, mul_one, one_mul, hc]

private lemma commute_one_sub_both {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hc : A * B = B * A) : (1 - A) * (1 - B) = (1 - B) * (1 - A) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, hc]; abel

private lemma list_commute_prod {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : ∀ (l : List (Matrix α α ℂ)),
    (∀ B ∈ l, A * B = B * A) → A * l.prod = l.prod * A
  | [], _ => by simp
  | B :: tl, h => by
    have hB : A * B = B * A := h B (by simp)
    have htl : A * tl.prod = tl.prod * A := list_commute_prod A tl (fun C hC => h C (by simp [hC]))
    simp only [List.prod_cons]
    calc A * (B * tl.prod) = (A * B) * tl.prod := (Matrix.mul_assoc _ _ _).symm
      _ = (B * A) * tl.prod := by rw [hB]
      _ = B * (A * tl.prod) := Matrix.mul_assoc _ _ _
      _ = B * (tl.prod * A) := by rw [htl]
      _ = (B * tl.prod) * A := (Matrix.mul_assoc _ _ _).symm

private lemma list_one_sub_prod_props {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l : List (Matrix α α ℂ)),
      (∀ A ∈ l, IsOrthProj A) →
      (∀ A ∈ l, ∀ B ∈ l, A * B = B * A) →
      let P := (l.map (fun A => 1 - A)).prod
      IsOrthProj P ∧
      (∀ A ∈ l, A * P = 0) ∧
      MatrixLe (1 - P) l.sum ∧
      (∀ v : α → ℂ, P.mulVec v = v ↔ ∀ A ∈ l, A.mulVec v = 0)
  | [], _, _ => by
    refine ⟨⟨Matrix.isHermitian_one, Matrix.one_mul 1⟩, ?_, ?_, ?_⟩
    · intro A hA; simp at hA
    · simp only [MatrixLe, List.map_nil, List.prod_nil, List.sum_nil, sub_self]
      exact Matrix.PosSemidef.zero
    · intro v; simp
  | A :: tl, hproj, hcomm => by
    have hA : IsOrthProj A := hproj A (by simp)
    have htl_proj : ∀ B ∈ tl, IsOrthProj B := fun B hB => hproj B (by simp [hB])
    have htl_comm : ∀ B ∈ tl, ∀ C ∈ tl, B * C = C * B :=
      fun B hB C hC => hcomm B (by simp [hB]) C (by simp [hC])
    obtain ⟨hQ_proj, hQ_ann, hQ_gap, hQ_fix⟩ := list_one_sub_prod_props tl htl_proj htl_comm
    set Q := (tl.map (fun B => 1 - B)).prod
    have hAQ : A * Q = Q * A := by
      apply list_commute_prod
      intro M hM
      rcases List.mem_map.mp hM with ⟨B, hB, rfl⟩
      exact commute_one_sub_right (hcomm A (by simp) B (by simp [hB]))
    have h1mA_proj : IsOrthProj (1 - A) := isOrthProj_sub_one hA
    have h1mA_Q : (1 - A) * Q = Q * (1 - A) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hAQ]
    have hP_proj : IsOrthProj ((1 - A) * Q) := isOrthProj_mul h1mA_proj hQ_proj h1mA_Q
    have hP_ann : ∀ B ∈ A :: tl, B * ((1 - A) * Q) = 0 := by
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hBtl
      · rw [← Matrix.mul_assoc, mul_sub, mul_one, hA.2, sub_self, Matrix.zero_mul]
      · have hBA : B * (1 - A) = (1 - A) * B :=
          commute_one_sub_right (hcomm B (by simp [hBtl]) A (by simp))
        calc B * ((1 - A) * Q) = (B * (1 - A)) * Q := (Matrix.mul_assoc _ _ _).symm
          _ = ((1 - A) * B) * Q := by rw [hBA]
          _ = (1 - A) * (B * Q) := Matrix.mul_assoc _ _ _
          _ = (1 - A) * 0 := by rw [hQ_ann B hBtl]
          _ = 0 := Matrix.mul_zero _
    have hP_gap : MatrixLe (1 - (1 - A) * Q) (A + tl.sum) := by
      unfold MatrixLe
      have hdiff : (A + tl.sum) - (1 - (1 - A) * Q) = (tl.sum - (1 - Q)) + A * (1 - Q) := by
        rw [sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [hdiff]
      have h1mQ_proj : IsOrthProj (1 - Q) := isOrthProj_sub_one hQ_proj
      have hA_1mQ : A * (1 - Q) = (1 - Q) * A := commute_one_sub_right hAQ
      exact hQ_gap.add (isOrthProj_posSemidef (isOrthProj_mul hA h1mQ_proj hA_1mQ))
    have hP_fix : ∀ v : α → ℂ, ((1 - A) * Q).mulVec v = v ↔ ∀ B ∈ A :: tl, B.mulVec v = 0 := by
      intro v
      constructor
      · intro hv B hB
        rw [← hv, Matrix.mulVec_mulVec, hP_ann B hB, Matrix.zero_mulVec]
      · intro hv
        have hvA : A.mulVec v = 0 := hv A (by simp)
        have hvQ : Q.mulVec v = v := (hQ_fix v).mpr (fun B hB => hv B (by simp [hB]))
        rw [← Matrix.mulVec_mulVec, hvQ, Matrix.sub_mulVec, Matrix.one_mulVec, hvA, sub_zero]
    simpa only [List.map_cons, List.prod_cons, List.sum_cons] using
      ⟨hP_proj, hP_ann, hP_gap, hP_fix⟩

private lemma isOrthProj_eq_of_fix_iff {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ P₂ : Matrix α α ℂ} (h₁ : IsOrthProj P₁) (h₂ : IsOrthProj P₂)
    (h : ∀ v : α → ℂ, P₁.mulVec v = v ↔ P₂.mulVec v = v) : P₁ = P₂ := by
  have h21 : P₂ * P₁ = P₁ := by
    ext i j
    have hcol : P₁.mulVec (fun k => P₁ k j) = fun k => P₁ k j := by
      funext k
      have := congr_fun (congr_fun h₁.2 k) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have := congr_fun ((h _).mp hcol) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h12 : P₁ * P₂ = P₂ := by
    ext i j
    have hcol : P₂.mulVec (fun k => P₂ k j) = fun k => P₂ k j := by
      funext k
      have := congr_fun (congr_fun h₂.2 k) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have := congr_fun ((h _).mpr hcol) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h12' : P₁ * P₂ = P₁ := by
    have ht := congr_arg Matrix.conjTranspose h21
    rwa [Matrix.conjTranspose_mul, h₁.1.eq, h₂.1.eq] at ht
  rw [← h12', h12]

private lemma embedOp_isOrthProj {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    (X : Finset Λ) {O : SpinOp X q} (hO : IsOrthProj O) :
    IsOrthProj (embedOp X O) := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : (∀ z, z ∉ X → y z = x z) ↔ (∀ z, z ∉ X → x z = y z) :=
      ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
    by_cases hxy : ∀ z, z ∉ X → x z = y z
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hxy) h),
          ite_eq_left_iff.mpr (fun h => absurd hxy h)]
      exact congr_fun (congr_fun hO.1.eq _) _
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hxy),
          ite_eq_right_iff.mpr (fun h => absurd h hxy), star_zero]
  · ext x y
    simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
    by_cases hxy : ∀ z, z ∉ X → x z = y z
    · rw [ite_eq_left_iff.mpr (fun h => absurd hxy h)]
      let e : Config X q × Config {z : Λ // z ∉ X} q ≃ Config Λ q := {
        toFun := fun p => mergeCfg X p.1 p.2
        invFun := fun z => (fun w => z w.1, fun w => z w.1)
        left_inv := fun ⟨cX, cE⟩ => by ext w <;> simp [mergeCfg, w.2]
        right_inv := fun z => by funext w; dsimp only; unfold mergeCfg; split_ifs <;> rfl
      }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
      let cE_x : Config {z : Λ // z ∉ X} q := fun w => x w.1
      rw [Finset.sum_eq_single cE_x]
      · have hterm : ∀ cX : Config X q,
            (if ∀ z, z ∉ X → x z = mergeCfg X cX cE_x z then O (fun z => x z.1) (fun z => mergeCfg X cX cE_x z.1) else 0) *
            (if ∀ z, z ∉ X → mergeCfg X cX cE_x z = y z then O (fun z => mergeCfg X cX cE_x z.1) (fun z => y z.1) else 0) =
            O (fun z => x z.1) cX * O cX (fun z => y z.1) := by
          intro cX
          have h1 : ∀ z, z ∉ X → x z = mergeCfg X cX cE_x z := fun z hz => by simp [mergeCfg, hz, cE_x]
          have h2 : ∀ z, z ∉ X → mergeCfg X cX cE_x z = y z := fun z hz => by
            rw [← h1 z hz]; exact hxy z hz
          rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          have hm : (fun z : X => mergeCfg X cX cE_x z.1) = cX := by funext z; simp [mergeCfg, z.2]
          rw [hm]
        dsimp only [e, Equiv.coe_fn_mk]
        simp_rw [hterm]
        have := congr_fun (congr_fun hO.2 (fun z => x z.1)) (fun z => y z.1)
        simpa [Matrix.mul_apply] using this
      · intro cE _ hcE
        refine Finset.sum_eq_zero (fun cX _ => ?_)
        dsimp only [e, Equiv.coe_fn_mk]
        have hnot : ¬(∀ z, z ∉ X → x z = mergeCfg X cX cE z) := by
          intro h; apply hcE; funext w
          have hw := h w.1 w.2; simpa [mergeCfg, w.2, cE_x] using hw.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      · intro h; exact absurd (Finset.mem_univ cE_x) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hxy)]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases h1 : ∀ z, z ∉ X → x z = u z
      · have h2 : ¬(∀ z, z ∉ X → u z = y z) := fun h => hxy (fun z hz => (h1 z hz).trans (h z hz))
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]

/-! ## Section 2: Surface-code block lattice geometry -/

private def numBlks (L R : ℕ) : ℕ := L / (2 * R + 3)

private lemma blkSide_pos (R : ℕ) : 0 < (2 * R + 3) := by omega

private lemma blkSide_le {R : ℕ} (hR : 1 ≤ R) : (2 * R + 3) ≤ 5 * R := by omega

private lemma numBlks_ge_two {L R : ℕ} (hR : 1 ≤ R) (hL : 10 * R ≤ L) : 2 ≤ numBlks L R := by
  unfold numBlks
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

private lemma numBlks_mul_le (L R : ℕ) : numBlks L R * (2 * R + 3) ≤ L :=
  Nat.div_mul_le_self L ((2 * R + 3))

private lemma L_le_ten_R_numBlks {L R : ℕ} (hR : 1 ≤ R) (hL : 10 * R ≤ L) :
    L ≤ 10 * R * numBlks L R := by
  have hBpos := blkSide_pos R
  have hBle := blkSide_le hR
  have hN2 := numBlks_ge_two hR hL
  have hlt : L < (numBlks L R + 1) * (2 * R + 3) := by
    unfold numBlks
    have := Nat.lt_div_mul_add hBpos (a := L)
    linarith
  have h1 : numBlks L R + 1 ≤ 2 * numBlks L R := by omega
  have h2 : (numBlks L R + 1) * (2 * R + 3) ≤ (2 * numBlks L R) * (5 * R) :=
    Nat.mul_le_mul h1 hBle
  linarith

private def blkSite (L R : ℕ) (bx by_ : Fin (numBlks L R)) (u v : Fin ((2 * R + 3))) : Site L :=
  (⟨bx.val * (2 * R + 3) + u.val, by
      have h1 : bx.val * (2 * R + 3) + u.val < (bx.val + 1) * (2 * R + 3) := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left u.isLt _
      have h2 : (bx.val + 1) * (2 * R + 3) ≤ numBlks L R * (2 * R + 3) :=
        Nat.mul_le_mul_right _ bx.isLt
      exact lt_of_lt_of_le h1 (le_trans h2 (numBlks_mul_le L R))⟩,
   ⟨by_.val * (2 * R + 3) + v.val, by
      have h1 : by_.val * (2 * R + 3) + v.val < (by_.val + 1) * (2 * R + 3) := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left v.isLt _
      have h2 : (by_.val + 1) * (2 * R + 3) ≤ numBlks L R * (2 * R + 3) :=
        Nat.mul_le_mul_right _ by_.isLt
      exact lt_of_lt_of_le h1 (le_trans h2 (numBlks_mul_le L R))⟩)

private lemma blkSite_div_mod (L R : ℕ) (bx by_ : Fin (numBlks L R)) (u v : Fin ((2 * R + 3))) :
    (blkSite L R bx by_ u v).1.val / (2 * R + 3) = bx.val ∧
    (blkSite L R bx by_ u v).1.val % (2 * R + 3) = u.val ∧
    (blkSite L R bx by_ u v).2.val / (2 * R + 3) = by_.val ∧
    (blkSite L R bx by_ u v).2.val % (2 * R + 3) = v.val := by
  have hB := blkSide_pos R
  dsimp only [blkSite]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt u.isLt, add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  · rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt v.isLt, add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

private lemma blkSite_eq_of_val {L R : ℕ} {bx by_ : Fin (numBlks L R)} {u₁ u₂ v₁ v₂ : Fin ((2 * R + 3))}
    (hu : u₁.val = u₂.val) (hv : v₁.val = v₂.val) :
    blkSite L R bx by_ u₁ v₁ = blkSite L R bx by_ u₂ v₂ := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp only [blkSite] <;> omega

private lemma blkSite_fst_div (L R : ℕ) (bx by_ : Fin (numBlks L R)) (u v : Fin ((2 * R + 3))) :
    (blkSite L R bx by_ u v).1.val / (2 * R + 3) = bx.val := (blkSite_div_mod L R bx by_ u v).1

private lemma blkSite_fst_mod (L R : ℕ) (bx by_ : Fin (numBlks L R)) (u v : Fin ((2 * R + 3))) :
    (blkSite L R bx by_ u v).1.val % (2 * R + 3) = u.val := (blkSite_div_mod L R bx by_ u v).2.1

private lemma blkSite_snd_div (L R : ℕ) (bx by_ : Fin (numBlks L R)) (u v : Fin ((2 * R + 3))) :
    (blkSite L R bx by_ u v).2.val / (2 * R + 3) = by_.val := (blkSite_div_mod L R bx by_ u v).2.2.1

private lemma blkSite_snd_mod (L R : ℕ) (bx by_ : Fin (numBlks L R)) (u v : Fin ((2 * R + 3))) :
    (blkSite L R bx by_ u v).2.val % (2 * R + 3) = v.val := (blkSite_div_mod L R bx by_ u v).2.2.2

private def isQubitSite (L R : ℕ) (x : Site L) : Prop :=
  x.1.val < numBlks L R * (2 * R + 3) ∧ x.2.val < numBlks L R * (2 * R + 3) ∧
    ((x.1.val % (2 * R + 3) % 2 = 1 ∧ x.2.val % (2 * R + 3) % 2 = 0) ∨
     (x.1.val % (2 * R + 3) % 2 = 0 ∧ 0 < x.1.val % (2 * R + 3) ∧ x.1.val % (2 * R + 3) < 2 * (R + 1) ∧ x.2.val % (2 * R + 3) % 2 = 1))

private instance (L R : ℕ) (x : Site L) : Decidable (isQubitSite L R x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ((_ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _))))

private def faceCenter (L R : ℕ) (bx by_ : Fin (numBlks L R)) (fi fj : Fin (R + 1)) : Site L :=
  blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val + 1, by omega⟩

private def starCenter (L R : ℕ) (bx by_ : Fin (numBlks L R)) (si : Fin R) (sj : Fin (R + 2)) : Site L :=
  blkSite L R bx by_ ⟨2 * (si.val + 1), by omega⟩ ⟨2 * sj.val, by omega⟩

private def faceSupp (L R : ℕ) (bx by_ : Fin (numBlks L R)) (fi fj : Fin (R + 1)) : Finset (Site L) :=
  Finset.univ.filter (fun x => isQubitSite L R x ∧ distL1 .openGrid L x (faceCenter L R bx by_ fi fj) = 1)

private def starSupp (L R : ℕ) (bx by_ : Fin (numBlks L R)) (si : Fin R) (sj : Fin (R + 2)) : Finset (Site L) :=
  Finset.univ.filter (fun x => isQubitSite L R x ∧ distL1 .openGrid L x (starCenter L R bx by_ si sj) = 1)

private lemma coordDist_le_openGrid (geom : Geometry) (L : ℕ) (a b : Fin L) :
    coordDist geom L a b ≤ coordDist .openGrid L a b := by
  cases geom
  · exact le_rfl
  · exact Nat.min_le_left _ _

private lemma distL1_le_openGrid (geom : Geometry) (L : ℕ) (x y : Site L) :
    distL1 geom L x y ≤ distL1 .openGrid L x y :=
  Nat.add_le_add (coordDist_le_openGrid geom L x.1 y.1) (coordDist_le_openGrid geom L x.2 y.2)

private lemma distL1_openGrid_triangle (L : ℕ) (x c y : Site L) :
    distL1 .openGrid L x y ≤ distL1 .openGrid L x c + distL1 .openGrid L c y := by
  unfold distL1 coordDist
  dsimp only
  have h1 : Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) ≤
      Int.natAbs ((x.1.val : ℤ) - (c.1.val : ℤ)) + Int.natAbs ((c.1.val : ℤ) - (y.1.val : ℤ)) := by
    have : (x.1.val : ℤ) - (y.1.val : ℤ) = ((x.1.val : ℤ) - (c.1.val : ℤ)) + ((c.1.val : ℤ) - (y.1.val : ℤ)) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  have h2 : Int.natAbs ((x.2.val : ℤ) - (y.2.val : ℤ)) ≤
      Int.natAbs ((x.2.val : ℤ) - (c.2.val : ℤ)) + Int.natAbs ((c.2.val : ℤ) - (y.2.val : ℤ)) := by
    have : (x.2.val : ℤ) - (y.2.val : ℤ) = ((x.2.val : ℤ) - (c.2.val : ℤ)) + ((c.2.val : ℤ) - (y.2.val : ℤ)) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  omega

private lemma diamLe_two_of_dist_one (geom : Geometry) (L : ℕ) (c : Site L) (S : Finset (Site L))
    (hS : ∀ x ∈ S, distL1 .openGrid L x c = 1) : DiamLe geom L 2 S := by
  intro x hx y hy
  have h1 := distL1_le_openGrid geom L x y
  have h2 := distL1_openGrid_triangle L x c y
  have hxc := hS x hx
  have hyc := hS y hy
  have hcy : distL1 .openGrid L c y = distL1 .openGrid L y c := by
    unfold distL1 coordDist; dsimp only
    rw [← Int.natAbs_neg ((c.1.val : ℤ) - (y.1.val : ℤ)), neg_sub,
        ← Int.natAbs_neg ((c.2.val : ℤ) - (y.2.val : ℤ)), neg_sub]
  omega

private lemma horEdge_isQubit (L R : ℕ) (bx by_ : Fin (numBlks L R))
    (i : Fin (R + 1)) (j : Fin (R + 2)) :
    isQubitSite L R (blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩) := by
  have hdm := blkSite_div_mod L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩
  dsimp only at hdm
  refine ⟨?_, ?_, Or.inl ⟨by rw [hdm.2.1]; omega, by rw [hdm.2.2.2]; omega⟩⟩
  · dsimp only [blkSite]
    have h1 : bx.val * (2 * R + 3) + (2 * i.val + 1) < (bx.val + 1) * (2 * R + 3) := by
      rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ bx.isLt)
  · dsimp only [blkSite]
    have h1 : by_.val * (2 * R + 3) + 2 * j.val < (by_.val + 1) * (2 * R + 3) := by
      rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ by_.isLt)

private lemma vertEdge_isQubit (L R : ℕ) (bx by_ : Fin (numBlks L R))
    (i : Fin R) (j : Fin (R + 1)) :
    isQubitSite L R (blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩) := by
  have hdm := blkSite_div_mod L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩
  dsimp only at hdm
  refine ⟨?_, ?_, Or.inr ⟨by rw [hdm.2.1]; omega, by rw [hdm.2.1]; omega, by rw [hdm.2.1]; omega, by rw [hdm.2.2.2]; omega⟩⟩
  · dsimp only [blkSite]
    have h1 : bx.val * (2 * R + 3) + 2 * (i.val + 1) < (bx.val + 1) * (2 * R + 3) := by
      rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ bx.isLt)
  · dsimp only [blkSite]
    have h1 : by_.val * (2 * R + 3) + (2 * j.val + 1) < (by_.val + 1) * (2 * R + 3) := by
      rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ by_.isLt)

private lemma mem_faceSupp_iff (L R : ℕ) (bx by_ : Fin (numBlks L R)) (fi fj : Fin (R + 1)) (x : Site L) :
    x ∈ faceSupp L R bx by_ fi fj ↔
      x = blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val, by omega⟩ ∨
      x = blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val + 2, by omega⟩ ∨
      (0 < fi.val ∧ x = blkSite L R bx by_ ⟨2 * fi.val, by omega⟩ ⟨2 * fj.val + 1, by omega⟩) ∨
      (fi.val + 1 < R + 1 ∧ x = blkSite L R bx by_ ⟨2 * fi.val + 2, by omega⟩ ⟨2 * fj.val + 1, by omega⟩) := by
  simp only [faceSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hqx, hd⟩
    unfold distL1 coordDist faceCenter blkSite at hd
    dsimp only at hd
    have h1 : (x.1.val = bx.val * (2 * R + 3) + (2 * fi.val + 1) ∧
               (x.2.val = by_.val * (2 * R + 3) + 2 * fj.val ∨ x.2.val = by_.val * (2 * R + 3) + (2 * fj.val + 2))) ∨
              (x.2.val = by_.val * (2 * R + 3) + (2 * fj.val + 1) ∧
               (x.1.val = bx.val * (2 * R + 3) + 2 * fi.val ∨ x.1.val = bx.val * (2 * R + 3) + (2 * fi.val + 2))) := by
      omega
    rcases h1 with ⟨hx1, hx2 | hx2⟩ | ⟨hx2, hx1 | hx1⟩
    · left; exact Prod.ext (Fin.ext hx1) (Fin.ext hx2)
    · right; left; exact Prod.ext (Fin.ext hx1) (Fin.ext hx2)
    · right; right; left
      have hB := blkSide_pos R
      have hmod1 : x.1.val % (2 * R + 3) = 2 * fi.val := by
        rw [hx1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hfi : 0 < fi.val := by
        rcases hqx.2.2 with ⟨hodd, _⟩ | ⟨_, hpos, _, _⟩
        · rw [hmod1] at hodd; omega
        · rw [hmod1] at hpos; omega
      exact ⟨hfi, Prod.ext (Fin.ext hx1) (Fin.ext hx2)⟩
    · right; right; right
      have hmod1 : x.1.val % (2 * R + 3) = 2 * fi.val + 2 := by
        rw [hx1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hfi : fi.val + 1 < R + 1 := by
        rcases hqx.2.2 with ⟨hodd, _⟩ | ⟨_, _, hlt, _⟩
        · rw [hmod1] at hodd; omega
        · rw [hmod1] at hlt; omega
      exact ⟨hfi, Prod.ext (Fin.ext hx1) (Fin.ext hx2)⟩
  · rintro (rfl | rfl | ⟨hfi, rfl⟩ | ⟨hfi, rfl⟩)
    · refine ⟨horEdge_isQubit L R bx by_ fi ⟨fj.val, by omega⟩, ?_⟩
      unfold distL1 coordDist faceCenter blkSite; dsimp only; omega
    · refine ⟨horEdge_isQubit L R bx by_ fi ⟨fj.val + 1, by omega⟩, ?_⟩
      unfold distL1 coordDist faceCenter blkSite; dsimp only; omega
    · have hq := vertEdge_isQubit L R bx by_ ⟨fi.val - 1, by omega⟩ fj
      have heq : blkSite L R bx by_ ⟨2 * fi.val, by omega⟩ ⟨2 * fj.val + 1, by omega⟩ =
          blkSite L R bx by_ ⟨2 * (fi.val - 1 + 1), by omega⟩ ⟨2 * fj.val + 1, by omega⟩ :=
        blkSite_eq_of_val (by dsimp only; omega) rfl
      refine ⟨by rwa [heq], ?_⟩
      unfold distL1 coordDist faceCenter blkSite; dsimp only; omega
    · have hq := vertEdge_isQubit L R bx by_ ⟨fi.val, by omega⟩ fj
      have heq : blkSite L R bx by_ ⟨2 * fi.val + 2, by omega⟩ ⟨2 * fj.val + 1, by omega⟩ =
          blkSite L R bx by_ ⟨2 * (fi.val + 1), by omega⟩ ⟨2 * fj.val + 1, by omega⟩ :=
        blkSite_eq_of_val (by dsimp only; omega) rfl
      refine ⟨by rwa [heq], ?_⟩
      unfold distL1 coordDist faceCenter blkSite; dsimp only; omega

private lemma mem_starSupp_iff (L R : ℕ) (bx by_ : Fin (numBlks L R)) (si : Fin R) (sj : Fin (R + 2)) (x : Site L) :
    x ∈ starSupp L R bx by_ si sj ↔
      x = blkSite L R bx by_ ⟨2 * si.val + 1, by omega⟩ ⟨2 * sj.val, by omega⟩ ∨
      x = blkSite L R bx by_ ⟨2 * si.val + 3, by omega⟩ ⟨2 * sj.val, by omega⟩ ∨
      (0 < sj.val ∧ x = blkSite L R bx by_ ⟨2 * (si.val + 1), by omega⟩ ⟨2 * sj.val - 1, by omega⟩) ∨
      (∃ hsj : sj.val < R + 1, x = blkSite L R bx by_ ⟨2 * (si.val + 1), by omega⟩ ⟨2 * sj.val + 1, by omega⟩) := by
  simp only [starSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hqx, hd⟩
    unfold distL1 coordDist starCenter blkSite at hd
    dsimp only at hd
    have h1 : (x.2.val = by_.val * (2 * R + 3) + 2 * sj.val ∧
               (x.1.val = bx.val * (2 * R + 3) + (2 * si.val + 1) ∨ x.1.val = bx.val * (2 * R + 3) + (2 * si.val + 3))) ∨
              (x.1.val = bx.val * (2 * R + 3) + 2 * (si.val + 1) ∧
               ((x.2.val + 1 = by_.val * (2 * R + 3) + 2 * sj.val) ∨ x.2.val = by_.val * (2 * R + 3) + (2 * sj.val + 1))) := by
      omega
    rcases h1 with ⟨hx2, hx1 | hx1⟩ | ⟨hx1, hx2 | hx2⟩
    · left; exact Prod.ext (Fin.ext hx1) (Fin.ext hx2)
    · right; left; exact Prod.ext (Fin.ext hx1) (Fin.ext hx2)
    · right; right; left
      have hmod1 : x.1.val % (2 * R + 3) = 2 * (si.val + 1) := by
        rw [hx1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod2_odd : x.2.val % (2 * R + 3) % 2 = 1 := by
        rcases hqx.2.2 with ⟨hodd, _⟩ | ⟨_, _, _, hodd⟩
        · rw [hmod1] at hodd; omega
        · exact hodd
      have hsj : 0 < sj.val := by
        by_contra h0
        have hsj0 : sj.val = 0 := by omega
        rw [hsj0] at hx2
        have hby_pos : 0 < by_.val := by
          by_contra hb0
          have : by_.val = 0 := by omega
          rw [this] at hx2; omega
        have hval : x.2.val = (by_.val - 1) * (2 * R + 3) + 2 * (R + 1) := by
          have : by_.val * (2 * R + 3) = (by_.val - 1) * (2 * R + 3) + (2 * R + 3) := by
            conv_lhs => rw [show by_.val = (by_.val - 1) + 1 by omega, add_mul, one_mul]
          omega
        have hmod2 : x.2.val % (2 * R + 3) = 2 * (R + 1) := by
          rw [hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmod2] at hmod2_odd; omega
      have hx2' : x.2.val = by_.val * (2 * R + 3) + (2 * sj.val - 1) := by omega
      exact ⟨hsj, Prod.ext (Fin.ext hx1) (Fin.ext hx2')⟩
    · right; right; right
      have hmod1 : x.1.val % (2 * R + 3) = 2 * (si.val + 1) := by
        rw [hx1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod2_odd : x.2.val % (2 * R + 3) % 2 = 1 := by
        rcases hqx.2.2 with ⟨hodd, _⟩ | ⟨_, _, _, hodd⟩
        · rw [hmod1] at hodd; omega
        · exact hodd
      have hsj : sj.val < R + 1 := by
        by_contra hge
        have hsjm : sj.val = R + 1 := by omega
        rw [hsjm] at hx2
        have hval : x.2.val = (by_.val + 1) * (2 * R + 3) := by
          rw [add_mul, one_mul]; omega
        have hmod2 : x.2.val % (2 * R + 3) = 0 := by
          rw [hval, Nat.mul_mod_left]
        rw [hmod2] at hmod2_odd; omega
      exact ⟨hsj, Prod.ext (Fin.ext hx1) (Fin.ext hx2)⟩
  · rintro (rfl | rfl | ⟨hsj, rfl⟩ | ⟨hsj, rfl⟩)
    · refine ⟨horEdge_isQubit L R bx by_ ⟨si.val, by omega⟩ sj, ?_⟩
      unfold distL1 coordDist starCenter blkSite; dsimp only; omega
    · have hq := horEdge_isQubit L R bx by_ ⟨si.val + 1, by omega⟩ sj
      have heq : blkSite L R bx by_ ⟨2 * si.val + 3, by omega⟩ ⟨2 * sj.val, by omega⟩ =
          blkSite L R bx by_ ⟨2 * (si.val + 1) + 1, by omega⟩ ⟨2 * sj.val, by omega⟩ :=
        blkSite_eq_of_val (by dsimp only; omega) rfl
      refine ⟨by rwa [heq], ?_⟩
      unfold distL1 coordDist starCenter blkSite; dsimp only; omega
    · have hq := vertEdge_isQubit L R bx by_ si ⟨sj.val - 1, by omega⟩
      have heq : blkSite L R bx by_ ⟨2 * (si.val + 1), by omega⟩ ⟨2 * sj.val - 1, by omega⟩ =
          blkSite L R bx by_ ⟨2 * (si.val + 1), by omega⟩ ⟨2 * (sj.val - 1) + 1, by omega⟩ :=
        blkSite_eq_of_val rfl (by dsimp only; omega)
      refine ⟨by rwa [heq], ?_⟩
      unfold distL1 coordDist starCenter blkSite; dsimp only; omega
    · refine ⟨vertEdge_isQubit L R bx by_ si ⟨sj.val, hsj⟩, ?_⟩
      unfold distL1 coordDist starCenter blkSite; dsimp only; omega

private lemma faceSupp_inter_starSupp_even (L R : ℕ)
    (bx by_ bx' by_' : Fin (numBlks L R))
    (fi fj : Fin (R + 1)) (si : Fin R) (sj : Fin (R + 2)) :
    (faceSupp L R bx by_ fi fj ∩ starSupp L R bx' by_' si sj).card % 2 = 0 := by
  by_cases hblk : bx = bx' ∧ by_ = by_'
  · rcases hblk with ⟨rfl, rfl⟩
    by_cases htouch : (si.val + 1 = fi.val ∨ si.val + 1 = fi.val + 1) ∧
                      (sj.val = fj.val ∨ sj.val = fj.val + 1)
    · -- Intersection has exact cardinality 2: one horizontal edge and one vertical edge!
      let eH := blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * sj.val, by omega⟩
      let eV := blkSite L R bx by_ ⟨2 * (si.val + 1), by omega⟩ ⟨2 * fj.val + 1, by omega⟩
      have hne : eH ≠ eV := by
        intro h
        have h1 : eH.1.val % (2 * R + 3) = eV.1.val % (2 * R + 3) := by rw [h]
        dsimp only [eH, eV] at h1
        rw [blkSite_fst_mod, blkSite_fst_mod] at h1; dsimp only at h1; omega
      have heq : faceSupp L R bx by_ fi fj ∩ starSupp L R bx by_ si sj = {eH, eV} := by
        ext x
        simp only [Finset.mem_inter, mem_faceSupp_iff, mem_starSupp_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hf, hs⟩
          rcases hf with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · left; rcases hs with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
              (have h1 := congr_arg (fun p : Site L => p.1.val) h;
               have h2 := congr_arg (fun p : Site L => p.2.val) h;
               dsimp only [blkSite] at h1 h2;
               exact blkSite_eq_of_val rfl (by dsimp only; omega))
          · left; rcases hs with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
              (have h1 := congr_arg (fun p : Site L => p.1.val) h;
               have h2 := congr_arg (fun p : Site L => p.2.val) h;
               dsimp only [blkSite] at h1 h2;
               exact blkSite_eq_of_val rfl (by dsimp only; omega))
          · right; rcases hs with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
              (have h1 := congr_arg (fun p : Site L => p.1.val) h;
               have h2 := congr_arg (fun p : Site L => p.2.val) h;
               dsimp only [blkSite] at h1 h2;
               exact blkSite_eq_of_val (by dsimp only; omega) rfl)
          · right; rcases hs with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
              (have h1 := congr_arg (fun p : Site L => p.1.val) h;
               have h2 := congr_arg (fun p : Site L => p.2.val) h;
               dsimp only [blkSite] at h1 h2;
               exact blkSite_eq_of_val (by dsimp only; omega) rfl)
        · rintro (rfl | rfl)
          · constructor
            · rcases htouch.2 with hj | hj
              · left; exact blkSite_eq_of_val rfl (by dsimp only; omega)
              · right; left; exact blkSite_eq_of_val rfl (by dsimp only; omega)
            · rcases htouch.1 with hi | hi
              · right; left; exact blkSite_eq_of_val (by dsimp only; omega) rfl
              · left; exact blkSite_eq_of_val (by dsimp only; omega) rfl
          · constructor
            · rcases htouch.1 with hi | hi
              · right; right; left; exact ⟨by omega, blkSite_eq_of_val (by dsimp only; omega) rfl⟩
              · right; right; right; exact ⟨by omega, blkSite_eq_of_val (by dsimp only; omega) rfl⟩
            · rcases htouch.2 with hj | hj
              · right; right; right; exact ⟨by omega, blkSite_eq_of_val rfl (by dsimp only; omega)⟩
              · right; right; left; exact ⟨by omega, blkSite_eq_of_val rfl (by dsimp only; omega)⟩
      rw [heq, Finset.card_pair hne]
    · have hempty : faceSupp L R bx by_ fi fj ∩ starSupp L R bx by_ si sj = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, mem_faceSupp_iff, mem_starSupp_iff] at hx
        rcases hx with ⟨hf, hs⟩
        rcases hf with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hs with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
        (have h1 := congr_arg (fun p : Site L => p.1.val) h;
         have h2 := congr_arg (fun p : Site L => p.2.val) h;
         dsimp only [blkSite] at h1 h2; omega)
      rw [hempty]; simp
  · have hempty : faceSupp L R bx by_ fi fj ∩ starSupp L R bx' by_' si sj = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter, mem_faceSupp_iff, mem_starSupp_iff] at hx
      rcases hx with ⟨hf, hs⟩
      have hdivF : x.1.val / (2 * R + 3) = bx.val ∧ x.2.val / (2 * R + 3) = by_.val := by
        rcases hf with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact ⟨blkSite_fst_div _ _ _ _ _ _, blkSite_snd_div _ _ _ _ _ _⟩
      have hdivS : x.1.val / (2 * R + 3) = bx'.val ∧ x.2.val / (2 * R + 3) = by_'.val := by
        rcases hs with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact ⟨blkSite_fst_div _ _ _ _ _ _, blkSite_snd_div _ _ _ _ _ _⟩
      exact hblk ⟨Fin.ext (hdivF.1.symm.trans hdivS.1), Fin.ext (hdivF.2.symm.trans hdivS.2)⟩
    rw [hempty]; simp

private lemma faceSupp_ne_singleton (L R : ℕ) (bx by_ : Fin (numBlks L R)) (fi fj : Fin (R + 1)) (z : Site L) :
    faceSupp L R bx by_ fi fj ≠ {z} := by
  intro h
  have h1 : blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val, by omega⟩ ∈ ({z} : Finset (Site L)) := by
    rw [← h, mem_faceSupp_iff]; left; rfl
  have h2 : blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val + 2, by omega⟩ ∈ ({z} : Finset (Site L)) := by
    rw [← h, mem_faceSupp_iff]; right; left; rfl
  have heq := (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  have h2' := congr_arg (fun p : Site L => p.2.val) heq
  dsimp only [blkSite] at h2'; omega

private lemma starSupp_ne_singleton (L R : ℕ) (bx by_ : Fin (numBlks L R)) (si : Fin R) (sj : Fin (R + 2)) (z : Site L) :
    starSupp L R bx by_ si sj ≠ {z} := by
  intro h
  have h1 : blkSite L R bx by_ ⟨2 * si.val + 1, by omega⟩ ⟨2 * sj.val, by omega⟩ ∈ ({z} : Finset (Site L)) := by
    rw [← h, mem_starSupp_iff]; left; rfl
  have h2 : blkSite L R bx by_ ⟨2 * si.val + 3, by omega⟩ ⟨2 * sj.val, by omega⟩ ∈ ({z} : Finset (Site L)) := by
    rw [← h, mem_starSupp_iff]; right; left; rfl
  have heq := (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  have h1' := congr_arg (fun p : Site L => p.1.val) heq
  dsimp only [blkSite] at h1'; omega

private lemma faceSupp_ne_starSupp (L R : ℕ) (bx by_ bx' by_' : Fin (numBlks L R))
    (fi fj : Fin (R + 1)) (si : Fin R) (sj : Fin (R + 2)) :
    faceSupp L R bx by_ fi fj ≠ starSupp L R bx' by_' si sj := by
  intro h
  have h1 : blkSite L R bx' by_' ⟨2 * si.val + 1, by omega⟩ ⟨2 * sj.val, by omega⟩ ∈ faceSupp L R bx by_ fi fj := by
    rw [h, mem_starSupp_iff]; left; rfl
  have h2 : blkSite L R bx' by_' ⟨2 * si.val + 3, by omega⟩ ⟨2 * sj.val, by omega⟩ ∈ faceSupp L R bx by_ fi fj := by
    rw [h, mem_starSupp_iff]; right; left; rfl
  rw [mem_faceSupp_iff] at h1 h2
  have h1x : (blkSite L R bx' by_' ⟨2 * si.val + 1, by omega⟩ ⟨2 * sj.val, by omega⟩).1.val =
      bx.val * (2 * R + 3) + (2 * fi.val + 1) := by
    rcases h1 with heq | heq | ⟨_, heq⟩ | ⟨_, heq⟩
    · exact congr_arg (fun p : Site L => p.1.val) heq
    · exact congr_arg (fun p : Site L => p.1.val) heq
    · have hm := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) heq
      rw [blkSite_fst_mod, blkSite_fst_mod] at hm; dsimp only at hm; omega
    · have hm := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) heq
      rw [blkSite_fst_mod, blkSite_fst_mod] at hm; dsimp only at hm; omega
  have h2x : (blkSite L R bx' by_' ⟨2 * si.val + 3, by omega⟩ ⟨2 * sj.val, by omega⟩).1.val =
      bx.val * (2 * R + 3) + (2 * fi.val + 1) := by
    rcases h2 with heq | heq | ⟨_, heq⟩ | ⟨_, heq⟩
    · exact congr_arg (fun p : Site L => p.1.val) heq
    · exact congr_arg (fun p : Site L => p.1.val) heq
    · have hm := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) heq
      rw [blkSite_fst_mod, blkSite_fst_mod] at hm; dsimp only at hm; omega
    · have hm := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) heq
      rw [blkSite_fst_mod, blkSite_fst_mod] at hm; dsimp only at hm; omega
  dsimp only [blkSite] at h1x h2x; omega

/-! ## Section 3: Configurations, coboundary bijection, and parity/flip lemmas -/

private lemma not_xor_left (a b : Bool) : (!(xor a b)) = xor (!a) b := by
  cases a <;> cases b <;> rfl

private lemma not_xor_right (a b : Bool) : (!(xor a b)) = xor a (!b) := by
  cases a <;> cases b <;> rfl

private lemma xor_not_not (a b : Bool) : xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> rfl

private def bitToFin {q : ℕ} (hq : 2 ≤ q) (b : Bool) : Fin q :=
  if b then ⟨1, hq⟩ else ⟨0, by omega⟩

private def swap01 {q : ℕ} (hq : 2 ≤ q) (a : Fin q) : Fin q :=
  if a.val = 0 then ⟨1, hq⟩ else if a.val = 1 then ⟨0, by omega⟩ else a

private lemma swap01_invol {q : ℕ} (hq : 2 ≤ q) (a : Fin q) :
    swap01 hq (swap01 hq a) = a := by
  unfold swap01
  by_cases h0 : a.val = 0
  · simp [h0]; exact Fin.ext h0.symm
  · by_cases h1 : a.val = 1
    · simp [h1]; exact Fin.ext h1.symm
    · simp [h0, h1]

private lemma swap01_bitToFin {q : ℕ} (hq : 2 ≤ q) (b : Bool) :
    swap01 hq (bitToFin hq b) = bitToFin hq (!b) := by
  cases b <;> simp [swap01, bitToFin]

private lemma swap01_lt_two_iff {q : ℕ} (hq : 2 ≤ q) (a : Fin q) :
    (swap01 hq a).val < 2 ↔ a.val < 2 := by
  unfold swap01; split_ifs <;> simp <;> omega

private lemma swap01_ne_self_of_lt_two {q : ℕ} (hq : 2 ≤ q) {a : Fin q} (ha : a.val < 2) :
    swap01 hq a ≠ a := by
  intro h
  have hv := congr_arg Fin.val h
  unfold swap01 at hv; split_ifs at hv <;> simp at hv <;> omega

private def flipSites {Λ : Type*} [DecidableEq Λ] {q : ℕ} (hq : 2 ≤ q)
    (S : Finset Λ) (x : Config Λ q) : Config Λ q :=
  fun z => if z ∈ S then swap01 hq (x z) else x z

private lemma flipSites_invol {Λ : Type*} [DecidableEq Λ] {q : ℕ} (hq : 2 ≤ q)
    (S : Finset Λ) (x : Config Λ q) :
    flipSites hq S (flipSites hq S x) = x := by
  funext z; unfold flipSites; split_ifs <;> simp [swap01_invol]

private lemma flipSites_comm {Λ : Type*} [DecidableEq Λ] {q : ℕ} (hq : 2 ≤ q)
    (S₁ S₂ : Finset Λ) (x : Config Λ q) :
    flipSites hq S₁ (flipSites hq S₂ x) = flipSites hq S₂ (flipSites hq S₁ x) := by
  funext z; unfold flipSites; split_ifs <;> rfl

private def ValidCfg (L R q : ℕ) (x : Config (Site L) q) : Prop :=
  ∀ z : Site L, if isQubitSite L R z then (x z).val < 2 else (x z).val = 0

private def parityOn {Λ : Type*} [DecidableEq Λ] {q : ℕ}
    (S : Finset Λ) (x : Config Λ q) : Bool :=
  decide ((S.filter (fun z => (x z).val = 1)).card % 2 = 1)

private lemma parityOn_flipSites {Λ : Type*} [DecidableEq Λ] {q : ℕ} (hq : 2 ≤ q)
    (F S : Finset Λ) (x : Config Λ q) (hx : ∀ z ∈ F ∩ S, (x z).val < 2) :
    parityOn F (flipSites hq S x) = xor (parityOn F x) (decide ((F ∩ S).card % 2 = 1)) := by
  unfold parityOn
  -- Split F into (F \ S) and (F ∩ S)
  have hF : F = (F \ S) ∪ (F ∩ S) := (Finset.sdiff_union_inter F S).symm
  have hdisj : Disjoint (F \ S) (F ∩ S) := Finset.disjoint_sdiff_inter F S
  have hcard : ∀ y : Config Λ q,
      (F.filter (fun z => (y z).val = 1)).card =
      ((F \ S).filter (fun z => (y z).val = 1)).card +
      ((F ∩ S).filter (fun z => (y z).val = 1)).card := by
    intro y
    conv_lhs => rw [hF, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)
  have houtside : (F \ S).filter (fun z => (flipSites hq S x z).val = 1) =
      (F \ S).filter (fun z => (x z).val = 1) := by
    refine Finset.filter_congr (fun z hz => ?_)
    have hzS : z ∉ S := (Finset.mem_sdiff.mp hz).2
    simp [flipSites, hzS]
  have hinside : ((F ∩ S).filter (fun z => (flipSites hq S x z).val = 1)).card +
      ((F ∩ S).filter (fun z => (x z).val = 1)).card = (F ∩ S).card := by
    have hcomp : (F ∩ S).filter (fun z => (flipSites hq S x z).val = 1) =
        (F ∩ S).filter (fun z => (x z).val ≠ 1) := by
      refine Finset.filter_congr (fun z hz => ?_)
      have hzS : z ∈ S := (Finset.mem_inter.mp hz).2
      have hlt : (x z).val < 2 := hx z hz
      simp only [flipSites, hzS, ↓reduceIte, swap01]
      split_ifs <;> simp <;> omega
    rw [hcomp, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := F ∩ S) (p := fun z => (x z).val = 1)
  rw [hcard (flipSites hq S x), hcard x, houtside]
  have haux : ∀ a b b' c : ℕ, b' + b = c →
      decide ((a + b') % 2 = 1) = xor (decide ((a + b) % 2 = 1)) (decide (c % 2 = 1)) := by
    intro a b b' c hbc
    by_cases h1 : (a + b) % 2 = 1 <;> by_cases h2 : c % 2 = 1
    · have h3 : ¬((a + b') % 2 = 1) := by omega
      simp [h1, h2, h3]
    · have h3 : (a + b') % 2 = 1 := by omega
      simp [h1, h2, h3]
    · have h3 : (a + b') % 2 = 1 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬((a + b') % 2 = 1) := by omega
      simp [h1, h2, h3]
  exact haux _ _ _ _ hinside

private def ClosedCfg (L R q : ℕ) (x : Config (Site L) q) : Prop :=
  ∀ (bx by_ : Fin (numBlks L R)) (fi fj : Fin (R + 1)),
    parityOn (faceSupp L R bx by_ fi fj) x = false

private abbrev LogBits (L R : ℕ) := (Fin (numBlks L R) × Fin (numBlks L R)) → Bool
private abbrev IntPot (L R : ℕ) := (Fin (numBlks L R) × Fin (numBlks L R)) → Fin R → Fin (R + 2) → Bool

private def extPot {L R : ℕ} (α : LogBits L R) (φ : IntPot L R)
    (blk : Fin (numBlks L R) × Fin (numBlks L R)) (i j : Fin (R + 2)) : Bool :=
  if h0 : i.val = 0 then false
  else if hlt : i.val < R + 1 then φ blk ⟨i.val - 1, by omega⟩ j
  else α blk

private def fullCoboundary {L R q : ℕ} (hq : 2 ≤ q) (α : LogBits L R) (φ : IntPot L R) :
    Config (Site L) q :=
  fun z =>
    if hz : isQubitSite L R z then
      let bx : Fin (numBlks L R) := ⟨z.1.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.1⟩
      let by_ : Fin (numBlks L R) := ⟨z.2.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.2.1⟩
      have hu : z.1.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
      have hv : z.2.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
      if hu_odd : z.1.val % (2 * R + 3) % 2 = 1 then
        have hi : z.1.val % (2 * R + 3) / 2 < R + 1 := by omega
        have hj : z.2.val % (2 * R + 3) / 2 < R + 2 := by omega
        bitToFin hq (xor (extPot α φ (bx, by_) ⟨z.1.val % (2 * R + 3) / 2, by omega⟩ ⟨z.2.val % (2 * R + 3) / 2, hj⟩)
                         (extPot α φ (bx, by_) ⟨z.1.val % (2 * R + 3) / 2 + 1, by omega⟩ ⟨z.2.val % (2 * R + 3) / 2, hj⟩))
      else
        have hi : z.1.val % (2 * R + 3) / 2 < R + 2 := by omega
        have hj : z.2.val % (2 * R + 3) / 2 < R + 1 := by
          rcases hz.2.2 with ⟨hodd, _⟩ | ⟨_, _, _, hv_odd⟩
          · exact absurd hodd hu_odd
          · omega
        bitToFin hq (xor (extPot α φ (bx, by_) ⟨z.1.val % (2 * R + 3) / 2, hi⟩ ⟨z.2.val % (2 * R + 3) / 2, by omega⟩)
                         (extPot α φ (bx, by_) ⟨z.1.val % (2 * R + 3) / 2, hi⟩ ⟨z.2.val % (2 * R + 3) / 2 + 1, by omega⟩))
    else ⟨0, by omega⟩

private lemma fullCoboundary_hor {L R q : ℕ} (hq : 2 ≤ q) (α : LogBits L R) (φ : IntPot L R)
    (bx by_ : Fin (numBlks L R)) (i : Fin (R + 1)) (j : Fin (R + 2)) :
    fullCoboundary hq α φ
      (blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩) =
    bitToFin hq (xor (extPot α φ (bx, by_) ⟨i.val, by omega⟩ j)
                     (extPot α φ (bx, by_) ⟨i.val + 1, by omega⟩ j)) := by
  have hqsite := horEdge_isQubit L R bx by_ i j
  have hdm := blkSite_div_mod L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩
  dsimp only at hdm
  unfold fullCoboundary
  simp only [hqsite, ↓reduceDIte]
  have hu_odd : (blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).1.val % (2 * R + 3) % 2 = 1 := by
    rw [hdm.2.1]; omega
  simp only [hu_odd, ↓reduceDIte]
  congr 1
  have hbx : (⟨(blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).1.val / (2 * R + 3),
      (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hqsite.1⟩ : Fin (numBlks L R)) = bx := Fin.ext hdm.1
  have hby : (⟨(blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).2.val / (2 * R + 3),
      (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hqsite.2.1⟩ : Fin (numBlks L R)) = by_ := Fin.ext hdm.2.2.1
  have hi : (blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).1.val % (2 * R + 3) / 2 = i.val := by
    rw [hdm.2.1]; omega
  have hj : (blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).2.val % (2 * R + 3) / 2 = j.val := by
    rw [hdm.2.2.2]; omega
  have h1 : (⟨(blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).1.val % (2 * R + 3) / 2, by omega⟩ : Fin (R + 2)) = ⟨i.val, by omega⟩ := Fin.ext hi
  have h2 : (⟨(blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).1.val % (2 * R + 3) / 2 + 1, by omega⟩ : Fin (R + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have h3 : (⟨(blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩).2.val % (2 * R + 3) / 2, by omega⟩ : Fin (R + 2)) = j := Fin.ext hj
  rw [hbx, hby, h1, h2, h3]

private lemma fullCoboundary_vert {L R q : ℕ} (hq : 2 ≤ q) (α : LogBits L R) (φ : IntPot L R)
    (bx by_ : Fin (numBlks L R)) (i : Fin R) (j : Fin (R + 1)) :
    fullCoboundary hq α φ
      (blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩) =
    bitToFin hq (xor (extPot α φ (bx, by_) ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩)
                     (extPot α φ (bx, by_) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)) := by
  have hqsite := vertEdge_isQubit L R bx by_ i j
  have hdm := blkSite_div_mod L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩
  dsimp only at hdm
  unfold fullCoboundary
  simp only [hqsite, ↓reduceDIte]
  have hu_even : ¬((blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).1.val % (2 * R + 3) % 2 = 1) := by
    rw [hdm.2.1]; omega
  simp only [hu_even, ↓reduceDIte]
  congr 1
  have hbx : (⟨(blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).1.val / (2 * R + 3),
      (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hqsite.1⟩ : Fin (numBlks L R)) = bx := Fin.ext hdm.1
  have hby : (⟨(blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).2.val / (2 * R + 3),
      (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hqsite.2.1⟩ : Fin (numBlks L R)) = by_ := Fin.ext hdm.2.2.1
  have hi : (blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).1.val % (2 * R + 3) / 2 = i.val + 1 := by
    rw [hdm.2.1]; omega
  have hj : (blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).2.val % (2 * R + 3) / 2 = j.val := by
    rw [hdm.2.2.2]; omega
  have h1 : (⟨(blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).1.val % (2 * R + 3) / 2, by omega⟩ : Fin (R + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext hi
  have h2 : (⟨(blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).2.val % (2 * R + 3) / 2, by omega⟩ : Fin (R + 2)) = ⟨j.val, by omega⟩ := Fin.ext hj
  have h3 : (⟨(blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩).2.val % (2 * R + 3) / 2 + 1, by omega⟩ : Fin (R + 2)) = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hbx, hby, h1, h2, h3]

private lemma fullCoboundary_valid {L R q : ℕ} (hq : 2 ≤ q) (α : LogBits L R) (φ : IntPot L R) :
    ValidCfg L R q (fullCoboundary hq α φ) := by
  intro z
  unfold fullCoboundary
  by_cases hz : isQubitSite L R z
  · simp only [hz, ↓reduceIte, ↓reduceDIte]
    split_ifs <;> (unfold bitToFin; split_ifs <;> simp)
  · simp only [hz, ↓reduceIte, ↓reduceDIte]

private lemma parityOn_faceSupp_eq {L R q : ℕ} (x : Config (Site L) q)
    (bx by_ : Fin (numBlks L R)) (fi fj : Fin (R + 1)) :
    parityOn (faceSupp L R bx by_ fi fj) x =
    xor (xor (decide ((x (blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val, by omega⟩)).val = 1))
             (decide ((x (blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val + 2, by omega⟩)).val = 1)))
        (xor (if 0 < fi.val then
                decide ((x (blkSite L R bx by_ ⟨2 * fi.val, by omega⟩ ⟨2 * fj.val + 1, by omega⟩)).val = 1)
              else false)
             (if fi.val + 1 < R + 1 then
                decide ((x (blkSite L R bx by_ ⟨2 * fi.val + 2, by omega⟩ ⟨2 * fj.val + 1, by omega⟩)).val = 1)
              else false)) := by
  let eB := blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val, by omega⟩
  let eT := blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val + 2, by omega⟩
  let eL := blkSite L R bx by_ ⟨2 * fi.val, by omega⟩ ⟨2 * fj.val + 1, by omega⟩
  let eR := blkSite L R bx by_ ⟨2 * fi.val + 2, by omega⟩ ⟨2 * fj.val + 1, by omega⟩
  have hBT : eB ≠ eT := fun h => by have := congr_arg (fun p : Site L => p.2.val) h; dsimp only [eB, eT, blkSite] at this; omega
  have hBL : eB ≠ eL := fun h => by have := congr_arg (fun p : Site L => p.1.val) h; dsimp only [eB, eL, blkSite] at this; omega
  have hBR : eB ≠ eR := fun h => by have := congr_arg (fun p : Site L => p.1.val) h; dsimp only [eB, eR, blkSite] at this; omega
  have hTL : eT ≠ eL := fun h => by have := congr_arg (fun p : Site L => p.1.val) h; dsimp only [eT, eL, blkSite] at this; omega
  have hTR : eT ≠ eR := fun h => by have := congr_arg (fun p : Site L => p.1.val) h; dsimp only [eT, eR, blkSite] at this; omega
  have hLR : eL ≠ eR := fun h => by have := congr_arg (fun p : Site L => p.1.val) h; dsimp only [eL, eR, blkSite] at this; omega
  have hset : faceSupp L R bx by_ fi fj =
      ({eB, eT} : Finset (Site L)) ∪ (if 0 < fi.val then {eL} else ∅) ∪ (if fi.val + 1 < R + 1 then {eR} else ∅) := by
    ext z; simp only [mem_faceSupp_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : 0 < fi.val <;> by_cases h2 : fi.val + 1 < R + 1 <;> simp [h1, h2, eB, eT, eL, eR, or_assoc]
  have hcard_eq : ((faceSupp L R bx by_ fi fj).filter (fun z => (x z).val = 1)).card =
      (if (x eB).val = 1 then 1 else 0) +
      (if (x eT).val = 1 then 1 else 0) +
      (if 0 < fi.val ∧ (x eL).val = 1 then 1 else 0) +
      (if fi.val + 1 < R + 1 ∧ (x eR).val = 1 then 1 else 0) := by
    rw [hset, Finset.card_filter]
    by_cases h1 : 0 < fi.val <;> by_cases h2 : fi.val + 1 < R + 1
    · simp only [h1, h2, ↓reduceIte, true_and]
      rw [Finset.sum_union (by simp [Finset.disjoint_singleton_right, hBR, hTR, hLR, Ne.symm]),
          Finset.sum_union (by simp [Finset.disjoint_singleton_right, hBL, hTL, Ne.symm]),
          Finset.sum_pair hBT, Finset.sum_singleton, Finset.sum_singleton]
    · simp only [h1, h2, ↓reduceIte, Finset.union_empty, true_and, false_and, add_zero]
      rw [Finset.sum_union (by simp [Finset.disjoint_singleton_right, hBL, hTL, Ne.symm]),
          Finset.sum_pair hBT, Finset.sum_singleton]
    · simp only [h1, h2, ↓reduceIte, Finset.union_empty, true_and, false_and, add_zero]
      rw [Finset.sum_union (by simp [Finset.disjoint_singleton_right, hBR, hTR, Ne.symm]),
          Finset.sum_pair hBT, Finset.sum_singleton]
    · simp only [h1, h2, ↓reduceIte, Finset.union_empty, false_and, add_zero]
      rw [Finset.sum_pair hBT]
  unfold parityOn
  rw [hcard_eq]
  change decide (((if (x eB).val = 1 then 1 else 0) + (if (x eT).val = 1 then 1 else 0) +
      (if 0 < fi.val ∧ (x eL).val = 1 then 1 else 0) + (if fi.val + 1 < R + 1 ∧ (x eR).val = 1 then 1 else 0)) % 2 = 1) =
    xor (xor (decide ((x eB).val = 1)) (decide ((x eT).val = 1)))
        (xor (if 0 < fi.val then decide ((x eL).val = 1) else false)
             (if fi.val + 1 < R + 1 then decide ((x eR).val = 1) else false))
  by_cases h1 : 0 < fi.val <;> by_cases h2 : fi.val + 1 < R + 1 <;>
  by_cases hb : (x eB).val = 1 <;> by_cases ht : (x eT).val = 1 <;>
  by_cases hl : (x eL).val = 1 <;> by_cases hr : (x eR).val = 1 <;>
  simp [h1, h2, hb, ht, hl, hr]

private lemma fullCoboundary_closed {L R q : ℕ} (hq : 2 ≤ q) (α : LogBits L R) (φ : IntPot L R) :
    ClosedCfg L R q (fullCoboundary hq α φ) := by
  intro bx by_ fi fj
  rw [parityOn_faceSupp_eq]
  have hbit : ∀ b : Bool, decide ((bitToFin hq b).val = 1) = b := by
    intro b; cases b <;> simp [bitToFin]
  have hB := fullCoboundary_hor hq α φ bx by_ fi ⟨fj.val, by omega⟩
  have hT := fullCoboundary_hor hq α φ bx by_ fi ⟨fj.val + 1, by omega⟩
  have hT' : blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val + 2, by omega⟩ =
      blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * (fj.val + 1), by omega⟩ :=
    blkSite_eq_of_val rfl (by dsimp only; omega)
  rw [hT', hB, hT, hbit, hbit]
  have hL : (if 0 < fi.val then
      decide ((fullCoboundary hq α φ (blkSite L R bx by_ ⟨2 * fi.val, by omega⟩ ⟨2 * fj.val + 1, by omega⟩)).val = 1)
      else false) =
      xor (extPot α φ (bx, by_) ⟨fi.val, by omega⟩ ⟨fj.val, by omega⟩)
          (extPot α φ (bx, by_) ⟨fi.val, by omega⟩ ⟨fj.val + 1, by omega⟩) := by
    by_cases hfi : 0 < fi.val
    · simp only [hfi, ↓reduceIte]
      have heq : blkSite L R bx by_ ⟨2 * fi.val, by omega⟩ ⟨2 * fj.val + 1, by omega⟩ =
          blkSite L R bx by_ ⟨2 * (fi.val - 1 + 1), by omega⟩ ⟨2 * fj.val + 1, by omega⟩ :=
        blkSite_eq_of_val (by dsimp only; omega) rfl
      rw [heq, fullCoboundary_vert hq α φ bx by_ ⟨fi.val - 1, by omega⟩ fj, hbit]
      have hfi' : (⟨fi.val - 1 + 1, by omega⟩ : Fin (R + 2)) = ⟨fi.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfi']
    · have hfi0 : fi.val = 0 := by omega
      simp [extPot, hfi0]
  have hR_side : (if fi.val + 1 < R + 1 then
      decide ((fullCoboundary hq α φ (blkSite L R bx by_ ⟨2 * fi.val + 2, by omega⟩ ⟨2 * fj.val + 1, by omega⟩)).val = 1)
      else false) =
      xor (extPot α φ (bx, by_) ⟨fi.val + 1, by omega⟩ ⟨fj.val, by omega⟩)
          (extPot α φ (bx, by_) ⟨fi.val + 1, by omega⟩ ⟨fj.val + 1, by omega⟩) := by
    by_cases hfi : fi.val + 1 < R + 1
    · simp only [hfi, ↓reduceIte]
      have heq : blkSite L R bx by_ ⟨2 * fi.val + 2, by omega⟩ ⟨2 * fj.val + 1, by omega⟩ =
          blkSite L R bx by_ ⟨2 * (fi.val + 1), by omega⟩ ⟨2 * fj.val + 1, by omega⟩ :=
        blkSite_eq_of_val (by dsimp only; omega) rfl
      rw [heq, fullCoboundary_vert hq α φ bx by_ ⟨fi.val, by omega⟩ fj, hbit]
    · have hne0 : ¬(fi.val + 1 = 0) := by omega
      simp only [hfi, ↓reduceIte, extPot, hne0, ↓reduceDIte, Bool.xor_self]
  rw [hL, hR_side]
  generalize extPot α φ (bx, by_) ⟨fi.val, _⟩ ⟨fj.val, _⟩ = a
  generalize extPot α φ (bx, by_) ⟨fi.val + 1, _⟩ ⟨fj.val, _⟩ = b
  generalize extPot α φ (bx, by_) ⟨fi.val, _⟩ ⟨fj.val + 1, _⟩ = c
  generalize extPot α φ (bx, by_) ⟨fi.val + 1, _⟩ ⟨fj.val + 1, _⟩ = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma bitToFin_inj {q : ℕ} (hq : 2 ≤ q) {b₁ b₂ : Bool}
    (h : bitToFin hq b₁ = bitToFin hq b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [bitToFin] at h ⊢

private lemma fullCoboundary_inj {L R q : ℕ} (hq : 2 ≤ q)
    {α₁ α₂ : LogBits L R} {φ₁ φ₂ : IntPot L R}
    (h : fullCoboundary hq α₁ φ₁ = fullCoboundary hq α₂ φ₂) :
    α₁ = α₂ ∧ φ₁ = φ₂ := by
  have hext : ∀ (bx by_ : Fin (numBlks L R)) (j : Fin (R + 2)) (i : ℕ) (hi : i < R + 2),
      extPot α₁ φ₁ (bx, by_) ⟨i, hi⟩ j = extPot α₂ φ₂ (bx, by_) ⟨i, hi⟩ j := by
    intro bx by_ j i
    induction i with
    | zero => intro hi; simp [extPot]
    | succ i ih =>
      intro hi
      have hhor := congr_fun h (blkSite L R bx by_ ⟨2 * i + 1, by omega⟩ ⟨2 * j.val, by omega⟩)
      rw [fullCoboundary_hor hq α₁ φ₁ bx by_ ⟨i, by omega⟩ j,
          fullCoboundary_hor hq α₂ φ₂ bx by_ ⟨i, by omega⟩ j] at hhor
      have hxor := bitToFin_inj hq hhor
      rw [ih (by omega)] at hxor
      revert hxor
      generalize extPot α₂ φ₂ (bx, by_) ⟨i, by omega⟩ j = a
      generalize extPot α₁ φ₁ (bx, by_) ⟨i + 1, hi⟩ j = b
      generalize extPot α₂ φ₂ (bx, by_) ⟨i + 1, hi⟩ j = c
      cases a <;> cases b <;> cases c <;> simp
  constructor
  · funext ⟨bx, by_⟩
    have h1 := hext bx by_ ⟨0, by omega⟩ (R + 1) (by omega)
    unfold extPot at h1
    have hne0 : ¬(R + 1 = 0) := by omega
    have hnlt : ¬(R + 1 < R + 1) := by omega
    simpa [hne0, hnlt] using h1
  · funext ⟨bx, by_⟩ si sj
    have h1 := hext bx by_ sj (si.val + 1) (by omega)
    unfold extPot at h1
    have hne0 : ¬(si.val + 1 = 0) := by omega
    have hlt : si.val + 1 < R + 1 := by omega
    have hsub : (⟨si.val + 1 - 1, by omega⟩ : Fin R) = si := Fin.ext (by dsimp only; omega)
    simpa [hne0, hlt, hsub] using h1

private def rowPrefixXor {L R q : ℕ} (x : Config (Site L) q)
    (bx by_ : Fin (numBlks L R)) (j : Fin (R + 2)) : (i : ℕ) → i < R + 2 → Bool
  | 0, _ => false
  | i + 1, hi =>
      xor (rowPrefixXor x bx by_ j i (by omega))
          (decide ((x (blkSite L R bx by_ ⟨2 * i + 1, by omega⟩ ⟨2 * j.val, by omega⟩)).val = 1))

private lemma fullCoboundary_surj {L R q : ℕ} (hq : 2 ≤ q) {x : Config (Site L) q}
    (hv : ValidCfg L R q x) (hc : ClosedCfg L R q x) :
    ∃ (α : LogBits L R) (φ : IntPot L R), fullCoboundary hq α φ = x := by
  -- Prove by induction on i ≤ R + 1 that rowPrefixXor matches vertical edges and is j-independent at i = R + 1
  have hvert : ∀ (bx by_ : Fin (numBlks L R)) (i : ℕ) (hi : i < R + 2) (j : Fin (R + 1)),
      xor (rowPrefixXor x bx by_ ⟨j.val, by omega⟩ i hi)
          (rowPrefixXor x bx by_ ⟨j.val + 1, by omega⟩ i hi) =
      if 0 < i ∧ i < R + 1 then
        decide ((x (blkSite L R bx by_ ⟨2 * i, by omega⟩ ⟨2 * j.val + 1, by omega⟩)).val = 1)
      else false := by
    intro bx by_ i
    induction i with
    | zero => intro hi j; simp [rowPrefixXor]
    | succ i ih =>
      intro hi j
      have hface := hc bx by_ ⟨i, by omega⟩ j
      rw [parityOn_faceSupp_eq] at hface
      have hih := ih (by omega) j
      have hT' : blkSite L R bx by_ ⟨2 * i + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩ =
          blkSite L R bx by_ ⟨2 * i + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ :=
        blkSite_eq_of_val rfl (by dsimp only; omega)
      rw [hT'] at hface
      simp only [rowPrefixXor]
      have hL_eq : (if 0 < i then
          decide ((x (blkSite L R bx by_ ⟨2 * i, by omega⟩ ⟨2 * j.val + 1, by omega⟩)).val = 1)
          else false) =
          xor (rowPrefixXor x bx by_ ⟨j.val, by omega⟩ i (by omega))
              (rowPrefixXor x bx by_ ⟨j.val + 1, by omega⟩ i (by omega)) := by
        rw [hih]
        have hi_lt : i < R + 1 := by omega
        by_cases h0 : 0 < i <;> simp [h0, hi_lt]
      rw [hL_eq] at hface
      have hR_eq : (if i + 1 < R + 1 then
          decide ((x (blkSite L R bx by_ ⟨2 * i + 2, by omega⟩ ⟨2 * j.val + 1, by omega⟩)).val = 1)
          else false) =
          if 0 < i + 1 ∧ i + 1 < R + 1 then
            decide ((x (blkSite L R bx by_ ⟨2 * (i + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩)).val = 1)
          else false := by
        have hpos : 0 < i + 1 := by omega
        have heq : blkSite L R bx by_ ⟨2 * i + 2, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
            blkSite L R bx by_ ⟨2 * (i + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩ :=
          blkSite_eq_of_val (by dsimp only; omega) rfl
        rw [heq]; simp [hpos]
      rw [hR_eq] at hface
      revert hface
      generalize rowPrefixXor x bx by_ ⟨j.val, by omega⟩ i (by omega) = p1
      generalize rowPrefixXor x bx by_ ⟨j.val + 1, by omega⟩ i (by omega) = p2
      generalize decide ((x (blkSite L R bx by_ ⟨2 * i + 1, _⟩ ⟨2 * j.val, _⟩)).val = 1) = hb
      generalize decide ((x (blkSite L R bx by_ ⟨2 * i + 1, _⟩ ⟨2 * (j.val + 1), _⟩)).val = 1) = ht
      generalize (if 0 < i + 1 ∧ i + 1 < R + 1 then decide ((x (blkSite L R bx by_ ⟨2 * (i + 1), _⟩ ⟨2 * j.val + 1, _⟩)).val = 1) else false) = hr
      cases p1 <;> cases p2 <;> cases hb <;> cases ht <;> cases hr <;> decide
  have hconst : ∀ (bx by_ : Fin (numBlks L R)) (j : ℕ) (hj : j < R + 2),
      rowPrefixXor x bx by_ ⟨j, hj⟩ (R + 1) (by omega) =
      rowPrefixXor x bx by_ ⟨0, by omega⟩ (R + 1) (by omega) := by
    intro bx by_ j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hstep := hvert bx by_ (R + 1) (by omega) ⟨j, by omega⟩
      have hnot : ¬(0 < R + 1 ∧ R + 1 < R + 1) := by omega
      simp only [hnot, ↓reduceIte] at hstep
      have heq : rowPrefixXor x bx by_ ⟨j + 1, hj⟩ (R + 1) (by omega) =
          rowPrefixXor x bx by_ ⟨j, by omega⟩ (R + 1) (by omega) := by
        revert hstep
        generalize rowPrefixXor x bx by_ ⟨j, by omega⟩ (R + 1) (by omega) = a
        generalize rowPrefixXor x bx by_ ⟨j + 1, hj⟩ (R + 1) (by omega) = b
        cases a <;> cases b <;> simp
      rw [heq, ih (by omega)]
  let α : LogBits L R := fun blk => rowPrefixXor x blk.1 blk.2 ⟨0, by omega⟩ (R + 1) (by omega)
  let φ : IntPot L R := fun blk si sj => rowPrefixXor x blk.1 blk.2 sj (si.val + 1) (by omega)
  have hext_eq : ∀ (bx by_ : Fin (numBlks L R)) (i j : Fin (R + 2)),
      extPot α φ (bx, by_) i j = rowPrefixXor x bx by_ j i.val i.isLt := by
    intro bx by_ i j
    unfold extPot
    split_ifs with h0 hlt
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi0]; rfl
    · dsimp only [φ]
      have : i.val - 1 + 1 = i.val := by omega
      simp only [this]
    · have him : i.val = R + 1 := by omega
      dsimp only [α]
      have h1 := (hconst bx by_ j.val j.isLt).symm
      have hi_eq : rowPrefixXor x bx by_ j i.val i.isLt =
          rowPrefixXor x bx by_ ⟨j.val, j.isLt⟩ (R + 1) (by omega) := by
        congr 1
      rw [hi_eq, h1]
  refine ⟨α, φ, ?_⟩
  funext z
  have hvz := hv z
  by_cases hz : isQubitSite L R z
  · simp only [hz, ↓reduceIte] at hvz
    let bx : Fin (numBlks L R) := ⟨z.1.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.1⟩
    let by_ : Fin (numBlks L R) := ⟨z.2.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.2.1⟩
    have hu_lt : z.1.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
    have hv_lt : z.2.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
    have hz_eq : z = blkSite L R bx by_ ⟨z.1.val % (2 * R + 3), hu_lt⟩ ⟨z.2.val % (2 * R + 3), hv_lt⟩ := by
      apply Prod.ext <;> apply Fin.ext <;> dsimp only [blkSite, bx, by_]
      · rw [Nat.mul_comm]; exact (Nat.div_add_mod z.1.val ((2 * R + 3))).symm
      · rw [Nat.mul_comm]; exact (Nat.div_add_mod z.2.val ((2 * R + 3))).symm
    have hbit_back : ∀ a : Fin q, a.val < 2 → bitToFin hq (decide (a.val = 1)) = a := by
      intro a ha; unfold bitToFin; split_ifs with h1
      · exact Fin.ext (by simp at h1; dsimp only; omega)
      · exact Fin.ext (by simp at h1; dsimp only; omega)
    rcases hz.2.2 with ⟨hu_odd, hv_even⟩ | ⟨hu_even, hu_pos, hu_lt2, hv_odd⟩
    · let i : Fin (R + 1) := ⟨z.1.val % (2 * R + 3) / 2, by omega⟩
      let j : Fin (R + 2) := ⟨z.2.val % (2 * R + 3) / 2, by omega⟩
      have hz_hor : z = blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ :=
        hz_eq.trans (blkSite_eq_of_val (by dsimp only [i]; omega) (by dsimp only [j]; omega))
      rw [hz_hor, fullCoboundary_hor, hext_eq, hext_eq]
      simp only [rowPrefixXor]
      have hcancel : ∀ a b : Bool, xor a (xor a b) = b := by intro a b; cases a <;> cases b <;> rfl
      rw [hcancel, ← hz_hor]
      exact hbit_back (x z) hvz
    · let i : Fin R := ⟨z.1.val % (2 * R + 3) / 2 - 1, by omega⟩
      let j : Fin (R + 1) := ⟨z.2.val % (2 * R + 3) / 2, by omega⟩
      have hz_vert : z = blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩ :=
        hz_eq.trans (blkSite_eq_of_val (by dsimp only [i]; omega) (by dsimp only [j]; omega))
      rw [hz_vert, fullCoboundary_vert, hext_eq, hext_eq, hvert]
      have hcond : 0 < i.val + 1 ∧ i.val + 1 < R + 1 := by omega
      simp only [hcond, ← hz_vert]
      exact hbit_back (x z) hvz
  · simp only [hz, ↓reduceIte] at hvz
    unfold fullCoboundary
    simp only [hz, ↓reduceDIte]
    exact Fin.ext hvz.symm

private def flipIntPot {L R : ℕ} (φ : IntPot L R)
    (blk : Fin (numBlks L R) × Fin (numBlks L R)) (si : Fin R) (sj : Fin (R + 2)) : IntPot L R :=
  fun blk' si' sj' => if blk' = blk ∧ si' = si ∧ sj' = sj then !(φ blk' si' sj') else φ blk' si' sj'

private lemma flipSites_starSupp_coboundary {L R q : ℕ} (hq : 2 ≤ q)
    (α : LogBits L R) (φ : IntPot L R)
    (bx by_ : Fin (numBlks L R)) (si : Fin R) (sj : Fin (R + 2)) :
    flipSites hq (starSupp L R bx by_ si sj) (fullCoboundary hq α φ) =
    fullCoboundary hq α (flipIntPot φ (bx, by_) si sj) := by
  have hext_flip : ∀ blk' i j,
      extPot α (flipIntPot φ (bx, by_) si sj) blk' i j =
      if blk' = (bx, by_) ∧ i.val = si.val + 1 ∧ j = sj then !(extPot α φ blk' i j)
      else extPot α φ blk' i j := by
    intro blk' i j
    unfold extPot flipIntPot
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hlt : i.val < R + 1
      · simp only [h0, hlt, ↓reduceDIte]
        have hiff : (blk' = (bx, by_) ∧ (⟨i.val - 1, by omega⟩ : Fin R) = si ∧ j = sj) ↔
            (blk' = (bx, by_) ∧ i.val = si.val + 1 ∧ j = sj) := by
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by have := congr_arg Fin.val h2; dsimp only at this; omega, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Fin.ext (by dsimp only; omega), h3⟩
        by_cases hc : blk' = (bx, by_) ∧ i.val = si.val + 1 ∧ j = sj
        · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hc) h), ite_eq_left_iff.mpr (fun h => absurd hc h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hc), ite_eq_right_iff.mpr (fun h => absurd h hc)]
      · have hne : ¬(blk' = (bx, by_) ∧ i.val = si.val + 1 ∧ j = sj) := by omega
        simp [h0, hlt, hne]
  funext z
  by_cases hz : isQubitSite L R z
  · let bx' : Fin (numBlks L R) := ⟨z.1.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.1⟩
    let by_' : Fin (numBlks L R) := ⟨z.2.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.2.1⟩
    have hu_lt : z.1.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
    have hv_lt : z.2.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
    have hz_eq : z = blkSite L R bx' by_' ⟨z.1.val % (2 * R + 3), hu_lt⟩ ⟨z.2.val % (2 * R + 3), hv_lt⟩ := by
      apply Prod.ext <;> apply Fin.ext <;> dsimp only [blkSite, bx', by_']
      · rw [Nat.mul_comm]; exact (Nat.div_add_mod z.1.val ((2 * R + 3))).symm
      · rw [Nat.mul_comm]; exact (Nat.div_add_mod z.2.val ((2 * R + 3))).symm
    rcases hz.2.2 with ⟨hu_odd, hv_even⟩ | ⟨hu_even, hu_pos, hu_lt2, hv_odd⟩
    · let i : Fin (R + 1) := ⟨z.1.val % (2 * R + 3) / 2, by omega⟩
      let j : Fin (R + 2) := ⟨z.2.val % (2 * R + 3) / 2, by omega⟩
      have hz_hor : z = blkSite L R bx' by_' ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ :=
        hz_eq.trans (blkSite_eq_of_val (by dsimp only [i]; omega) (by dsimp only [j]; omega))
      rw [hz_hor]
      unfold flipSites
      rw [fullCoboundary_hor, fullCoboundary_hor, hext_flip, hext_flip]
      have hmem_iff : blkSite L R bx' by_' ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ ∈ starSupp L R bx by_ si sj ↔
          (bx', by_') = (bx, by_) ∧ (i.val = si.val + 1 ∨ i.val + 1 = si.val + 1) ∧ j = sj := by
        rw [mem_starSupp_iff]
        constructor
        · rintro (h | h | ⟨_, h⟩ | ⟨_, h⟩)
          · have h1 := congr_arg (fun p : Site L => p.1.val / (2 * R + 3)) h
            have h2 := congr_arg (fun p : Site L => p.2.val / (2 * R + 3)) h
            have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            have h4 := congr_arg (fun p : Site L => p.2.val % (2 * R + 3)) h
            rw [blkSite_fst_div, blkSite_fst_div] at h1
            rw [blkSite_snd_div, blkSite_snd_div] at h2
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3
            rw [blkSite_snd_mod, blkSite_snd_mod] at h4
            dsimp only at h3 h4
            exact ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Or.inr (by omega), Fin.ext (by omega)⟩
          · have h1 := congr_arg (fun p : Site L => p.1.val / (2 * R + 3)) h
            have h2 := congr_arg (fun p : Site L => p.2.val / (2 * R + 3)) h
            have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            have h4 := congr_arg (fun p : Site L => p.2.val % (2 * R + 3)) h
            rw [blkSite_fst_div, blkSite_fst_div] at h1
            rw [blkSite_snd_div, blkSite_snd_div] at h2
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3
            rw [blkSite_snd_mod, blkSite_snd_mod] at h4
            dsimp only at h3 h4
            exact ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Or.inl (by omega), Fin.ext (by omega)⟩
          · have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3; dsimp only at h3; omega
          · have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3; dsimp only at h3; omega
        · rintro ⟨hblk, hi | hi, hj⟩
          · rcases Prod.mk.inj hblk with ⟨rfl, rfl⟩; subst hj
            right; left; exact blkSite_eq_of_val (by dsimp only; omega) rfl
          · rcases Prod.mk.inj hblk with ⟨rfl, rfl⟩; subst hj
            left; exact blkSite_eq_of_val (by dsimp only; omega) rfl
      by_cases hmem : blkSite L R bx' by_' ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ ∈ starSupp L R bx by_ si sj
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), swap01_bitToFin]
        rcases hmem_iff.mp hmem with ⟨hblk, hi | hi, hj⟩
        · have hne : ¬(si.val + 1 + 1 = si.val + 1) := by omega
          simp only [hblk, hi, hj, hne, and_self, false_and, and_false, ↓reduceIte]
          congr 1; exact not_xor_left _ _
        · have hne : ¬(i.val = si.val + 1) := by omega
          simp only [hblk, hi, hj, hne, and_self, false_and, and_false, ↓reduceIte]
          congr 1; exact not_xor_right _ _
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)]
        have h1 : ¬((bx', by_') = (bx, by_) ∧ i.val = si.val + 1 ∧ j = sj) :=
          fun h => hmem (hmem_iff.mpr ⟨h.1, Or.inl h.2.1, h.2.2⟩)
        have h2 : ¬((bx', by_') = (bx, by_) ∧ i.val + 1 = si.val + 1 ∧ j = sj) :=
          fun h => hmem (hmem_iff.mpr ⟨h.1, Or.inr h.2.1, h.2.2⟩)
        simp only [h1, h2, ↓reduceIte]
    · let i : Fin R := ⟨z.1.val % (2 * R + 3) / 2 - 1, by omega⟩
      let j : Fin (R + 1) := ⟨z.2.val % (2 * R + 3) / 2, by omega⟩
      have hz_vert : z = blkSite L R bx' by_' ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩ :=
        hz_eq.trans (blkSite_eq_of_val (by dsimp only [i]; omega) (by dsimp only [j]; omega))
      rw [hz_vert]
      unfold flipSites
      rw [fullCoboundary_vert, fullCoboundary_vert, hext_flip, hext_flip]
      have hmem_iff : blkSite L R bx' by_' ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩ ∈ starSupp L R bx by_ si sj ↔
          (bx', by_') = (bx, by_) ∧ i = si ∧ (j.val = sj.val ∨ j.val + 1 = sj.val) := by
        rw [mem_starSupp_iff]
        constructor
        · rintro (h | h | ⟨hsj, h⟩ | ⟨hsj, h⟩)
          · have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3; dsimp only at h3; omega
          · have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3; dsimp only at h3; omega
          · have h1 := congr_arg (fun p : Site L => p.1.val / (2 * R + 3)) h
            have h2 := congr_arg (fun p : Site L => p.2.val / (2 * R + 3)) h
            have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            have h4 := congr_arg (fun p : Site L => p.2.val % (2 * R + 3)) h
            rw [blkSite_fst_div, blkSite_fst_div] at h1
            rw [blkSite_snd_div, blkSite_snd_div] at h2
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3
            rw [blkSite_snd_mod, blkSite_snd_mod] at h4
            dsimp only at h3 h4
            exact ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Fin.ext (by omega), Or.inr (by omega)⟩
          · have h1 := congr_arg (fun p : Site L => p.1.val / (2 * R + 3)) h
            have h2 := congr_arg (fun p : Site L => p.2.val / (2 * R + 3)) h
            have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) h
            have h4 := congr_arg (fun p : Site L => p.2.val % (2 * R + 3)) h
            rw [blkSite_fst_div, blkSite_fst_div] at h1
            rw [blkSite_snd_div, blkSite_snd_div] at h2
            rw [blkSite_fst_mod, blkSite_fst_mod] at h3
            rw [blkSite_snd_mod, blkSite_snd_mod] at h4
            dsimp only at h3 h4
            exact ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Fin.ext (by omega), Or.inl (by omega)⟩
        · rintro ⟨hblk, rfl, hj | hj⟩
          · rcases Prod.mk.inj hblk with ⟨rfl, rfl⟩
            right; right; right; exact ⟨by omega, blkSite_eq_of_val rfl (by dsimp only; omega)⟩
          · rcases Prod.mk.inj hblk with ⟨rfl, rfl⟩
            right; right; left; exact ⟨by omega, blkSite_eq_of_val rfl (by dsimp only; omega)⟩
      by_cases hmem : blkSite L R bx' by_' ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩ ∈ starSupp L R bx by_ si sj
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), swap01_bitToFin]
        rcases hmem_iff.mp hmem with ⟨hblk, rfl, hj | hj⟩
        · have hj1 : (⟨j.val, by omega⟩ : Fin (R + 2)) = sj := Fin.ext hj
          have hj2 : (⟨j.val + 1, by omega⟩ : Fin (R + 2)) ≠ sj := fun h => by have := congr_arg Fin.val h; dsimp only at this; omega
          simp only [hblk, hj1, hj2, and_self, and_false, ↓reduceIte]
          congr 1; exact not_xor_left _ _
        · have hj2 : (⟨j.val + 1, by omega⟩ : Fin (R + 2)) = sj := Fin.ext hj
          have hj1 : (⟨j.val, by omega⟩ : Fin (R + 2)) ≠ sj := fun h => by have := congr_arg Fin.val h; dsimp only at this; omega
          simp only [hblk, hj1, hj2, and_self, and_false, ↓reduceIte]
          congr 1; exact not_xor_right _ _
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)]
        have h1 : ¬((bx', by_') = (bx, by_) ∧ i.val + 1 = si.val + 1 ∧ (⟨j.val, by omega⟩ : Fin (R + 2)) = sj) :=
          fun h => hmem (hmem_iff.mpr ⟨h.1, Fin.ext (by omega), Or.inl (congr_arg Fin.val h.2.2)⟩)
        have h2 : ¬((bx', by_') = (bx, by_) ∧ i.val + 1 = si.val + 1 ∧ (⟨j.val + 1, by omega⟩ : Fin (R + 2)) = sj) :=
          fun h => hmem (hmem_iff.mpr ⟨h.1, Fin.ext (by omega), Or.inr (congr_arg Fin.val h.2.2)⟩)
        simp only [h1, h2, ↓reduceIte]
  · have hnot : z ∉ starSupp L R bx by_ si sj := fun hm => hz (Finset.mem_filter.mp hm).2.1
    simp [flipSites, hnot, fullCoboundary, hz]

/-! ## Section 4: Local projector operators and full sharpness theorem -/

private def onSiteProj (L R q : ℕ) (S : Finset (Site L)) : SpinOp S q :=
  Matrix.of (fun c₁ c₂ =>
    if c₁ = c₂ then
      if ∀ z : S, if isQubitSite L R z.1 then (c₁ z).val < 2 else (c₁ z).val = 0 then 0 else 1
    else 0)

private def zFaceProj (L q : ℕ) (S : Finset (Site L)) : SpinOp S q :=
  Matrix.of (fun c₁ c₂ =>
    if c₁ = c₂ then
      if (∀ z : S, (c₁ z).val < 2) ∧ (Finset.univ.filter (fun z : S => (c₁ z).val = 1)).card % 2 = 1 then 1 else 0
    else 0)

private noncomputable def xStarProj {L q : ℕ} (hq : 2 ≤ q) (S : Finset (Site L)) : SpinOp S q :=
  Matrix.of (fun c₁ c₂ =>
    if (∀ z : S, (c₁ z).val < 2) ∧ (∀ z : S, (c₂ z).val < 2) then
      if c₁ = c₂ then (1 / 2 : ℂ)
      else if c₂ = (fun z : S => swap01 hq (c₁ z)) then (-1 / 2 : ℂ)
      else 0
    else 0)

private lemma onSiteProj_isOrthProj (L R q : ℕ) (S : Finset (Site L)) :
    IsOrthProj (onSiteProj L R q S) := by
  refine ⟨?_, ?_⟩
  · ext c₁ c₂; simp only [onSiteProj, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : c₁ = c₂
    · subst h; simp only [↓reduceIte]; split_ifs <;> simp
    · have h' : c₂ ≠ c₁ := fun hc => h hc.symm; simp [h, h']
  · ext c₁ c₂; simp only [Matrix.mul_apply, onSiteProj, Matrix.of_apply]
    rw [Finset.sum_eq_single c₁]
    · by_cases h : c₁ = c₂
      · subst h; simp only [↓reduceIte]; split_ifs <;> simp
      · simp [h]
    · intro c _ hc; simp [hc.symm]
    · intro h; exact absurd (Finset.mem_univ c₁) h

private lemma zFaceProj_isOrthProj (L q : ℕ) (S : Finset (Site L)) :
    IsOrthProj (zFaceProj L q S) := by
  refine ⟨?_, ?_⟩
  · ext c₁ c₂; simp only [zFaceProj, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : c₁ = c₂
    · subst h; simp only [↓reduceIte]; split_ifs <;> simp
    · have h' : c₂ ≠ c₁ := fun hc => h hc.symm; simp [h, h']
  · ext c₁ c₂; simp only [Matrix.mul_apply, zFaceProj, Matrix.of_apply]
    rw [Finset.sum_eq_single c₁]
    · by_cases h : c₁ = c₂
      · subst h; simp only [↓reduceIte]; split_ifs <;> simp
      · simp [h]
    · intro c _ hc; simp [hc.symm]
    · intro h; exact absurd (Finset.mem_univ c₁) h

private lemma xStarProj_isOrthProj {L q : ℕ} (hq : 2 ≤ q) (S : Finset (Site L)) (hS : S.Nonempty) :
    IsOrthProj (xStarProj hq S) := by
  let t : Config S q → Config S q := fun c z => swap01 hq (c z)
  have ht_invol : ∀ c, t (t c) = c := fun c => funext (fun z => swap01_invol hq (c z))
  have ht_lt : ∀ c, (∀ z : S, (t c z).val < 2) ↔ (∀ z : S, (c z).val < 2) :=
    fun c => ⟨fun h z => (swap01_lt_two_iff hq (c z)).mp (h z),
              fun h z => (swap01_lt_two_iff hq (c z)).mpr (h z)⟩
  have ht_ne : ∀ c, (∀ z : S, (c z).val < 2) → t c ≠ c := by
    intro c hc h
    rcases hS with ⟨z₀, hz₀⟩
    exact swap01_ne_self_of_lt_two hq (hc ⟨z₀, hz₀⟩) (congr_fun h ⟨z₀, hz₀⟩)
  refine ⟨?_, ?_⟩
  · ext c₁ c₂; simp only [xStarProj, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hv : (∀ z : S, (c₁ z).val < 2) ∧ (∀ z : S, (c₂ z).val < 2)
    · have hv' : (∀ z : S, (c₂ z).val < 2) ∧ (∀ z : S, (c₁ z).val < 2) := ⟨hv.2, hv.1⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hv' h), ite_eq_left_iff.mpr (fun h => absurd hv h)]
      by_cases h1 : c₁ = c₂
      · subst h1; simp
      · have h1' : c₂ ≠ c₁ := fun h => h1 h.symm
        by_cases h2 : c₂ = t c₁
        · have h2' : c₁ = t c₂ := by rw [h2, ht_invol]
          simp only [h1, h1', ↓reduceIte]
          rw [ite_eq_left_iff.mpr (fun h => absurd h2' h), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          simp
        · have h2' : c₁ ≠ t c₂ := fun h => h2 (by rw [h, ht_invol])
          simp only [h1, h1', ↓reduceIte]
          rw [ite_eq_right_iff.mpr (fun h => absurd h h2'), ite_eq_right_iff.mpr (fun h => absurd h h2)]
          simp
    · have hv' : ¬((∀ z : S, (c₂ z).val < 2) ∧ (∀ z : S, (c₁ z).val < 2)) :=
        fun h => hv ⟨h.2, h.1⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h hv'), ite_eq_right_iff.mpr (fun h => absurd h hv), star_zero]
  · ext c₁ c₂; simp only [Matrix.mul_apply, xStarProj, Matrix.of_apply]
    by_cases hv : (∀ z : S, (c₁ z).val < 2) ∧ (∀ z : S, (c₂ z).val < 2)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hv h)]
      have hne : t c₁ ≠ c₁ := ht_ne c₁ hv.1
      have hsum : ∑ c : Config S q,
          (if (∀ z : S, (c₁ z).val < 2) ∧ (∀ z : S, (c z).val < 2) then
            if c₁ = c then (1 / 2 : ℂ) else if c = t c₁ then (-1 / 2 : ℂ) else 0 else 0) *
          (if (∀ z : S, (c z).val < 2) ∧ (∀ z : S, (c₂ z).val < 2) then
            if c = c₂ then (1 / 2 : ℂ) else if c₂ = t c then (-1 / 2 : ℂ) else 0 else 0) =
          (if c₁ = c₂ then (1 / 2 : ℂ) else if c₂ = t c₁ then (-1 / 2 : ℂ) else 0) := by
        rw [Finset.sum_eq_add c₁ (t c₁) hne.symm]
        · have hvt : ∀ z : S, (t c₁ z).val < 2 := (ht_lt c₁).mpr hv.1
          simp only [hv.1, hv.2, hvt, and_self, ↓reduceIte, hne.symm, ht_invol]
          by_cases h1 : c₁ = c₂
          · subst h1; simp [hne]; ring
          · by_cases h2 : c₂ = t c₁
            · subst h2; simp [h1]; ring
            · have h2' : t c₁ ≠ c₂ := fun h => h2 h.symm
              have h1' : c₂ ≠ c₁ := fun h => h1 h.symm
              simp [h1, h2, h2', h1']
        · intro c _ ⟨hc1, hct⟩
          have hc1' : c₁ ≠ c := fun h => hc1 h.symm
          simp [hc1', hct]
        · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro h; exact absurd (Finset.mem_univ (t c₁)) h
      exact hsum
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      by_cases hv1 : ∀ z : S, (c₁ z).val < 2
      · have hv2 : ¬(∀ z : S, (c₂ z).val < 2) := fun h => hv ⟨hv1, h⟩
        have h0 : (if (∀ z : S, (c z).val < 2) ∧ (∀ z : S, (c₂ z).val < 2) then
            if c = c₂ then (1 / 2 : ℂ) else if c₂ = t c then (-1 / 2 : ℂ) else 0 else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => False.elim (hv2 h.2))
        rw [h0, mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hv1 h.1)), zero_mul]

private lemma embedOp_xStarProj_apply {L q : ℕ} (hq : 2 ≤ q) (S : Finset (Site L)) (_hS : S.Nonempty)
    (x y : Config (Site L) q) :
    embedOp S (xStarProj hq S) x y =
      if (∀ z ∈ S, (x z).val < 2) ∧ (∀ z ∈ S, (y z).val < 2) then
        if x = y then (1 / 2 : ℂ)
        else if y = flipSites hq S x then (-1 / 2 : ℂ)
        else 0
      else 0 := by
  unfold embedOp xStarProj
  simp only [Matrix.of_apply]
  have hv_iff : ∀ u : Config (Site L) q, (∀ z : S, (u z.1).val < 2) ↔ (∀ z ∈ S, (u z).val < 2) :=
    fun u => ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z.1 z.2⟩
  by_cases hout : ∀ z, z ∉ S → x z = y z
  · rw [ite_eq_left_iff.mpr (fun h => absurd hout h)]
    have heq_iff : (fun z : S => x z.1) = (fun z : S => y z.1) ↔ x = y := by
      constructor
      · intro h; funext z
        by_cases hz : z ∈ S
        · exact congr_fun h ⟨z, hz⟩
        · exact hout z hz
      · intro h; subst h; rfl
    have hflip_iff : (fun z : S => y z.1) = (fun z : S => swap01 hq (x z.1)) ↔ y = flipSites hq S x := by
      constructor
      · intro h; funext z; unfold flipSites
        by_cases hz : z ∈ S
        · simp only [hz, ↓reduceIte]; exact congr_fun h ⟨z, hz⟩
        · simp only [hz, ↓reduceIte]; exact (hout z hz).symm
      · intro h; funext z; rw [h]; simp [flipSites, z.2]
    by_cases hv : (∀ z ∈ S, (x z).val < 2) ∧ (∀ z ∈ S, (y z).val < 2)
    · have hv' : (∀ z : S, (x z.1).val < 2) ∧ (∀ z : S, (y z.1).val < 2) :=
        ⟨(hv_iff x).mpr hv.1, (hv_iff y).mpr hv.2⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hv' h), ite_eq_left_iff.mpr (fun h => absurd hv h)]
      by_cases h1 : x = y
      · rw [ite_eq_left_iff.mpr (fun h => absurd (heq_iff.mpr h1) h), ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd (heq_iff.mp h) h1), ite_eq_right_iff.mpr (fun h => absurd h h1)]
        by_cases h2 : y = flipSites hq S x
        · rw [ite_eq_left_iff.mpr (fun h => absurd (hflip_iff.mpr h2) h), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hflip_iff.mp h) h2), ite_eq_right_iff.mpr (fun h => absurd h h2)]
    · have hv' : ¬((∀ z : S, (x z.1).val < 2) ∧ (∀ z : S, (y z.1).val < 2)) :=
        fun h => hv ⟨(hv_iff x).mp h.1, (hv_iff y).mp h.2⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h hv'), ite_eq_right_iff.mpr (fun h => absurd h hv)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hout)]
    have h1 : x ≠ y := fun h => hout (fun z _ => by rw [h])
    have h2 : y ≠ flipSites hq S x := fun h => hout (fun z hz => by rw [h]; simp [flipSites, hz])
    split_ifs <;> simp_all

private lemma embedOp_zFaceProj_apply (L q : ℕ) (S : Finset (Site L)) (x y : Config (Site L) q) :
    embedOp S (zFaceProj L q S) x y =
      if x = y then
        if (∀ z ∈ S, (x z).val < 2) ∧ parityOn S x = true then 1 else 0
      else 0 := by
  unfold embedOp zFaceProj
  simp only [Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    have htriv : ∀ z, z ∉ S → x z = x z := fun _ _ => rfl
    rw [ite_eq_left_iff.mpr (fun h => absurd htriv h)]
    simp only [↓reduceIte]
    have hiff : ((∀ z : S, (x z.1).val < 2) ∧ (Finset.univ.filter (fun z : S => (x z.1).val = 1)).card % 2 = 1) ↔
        ((∀ z ∈ S, (x z).val < 2) ∧ parityOn S x = true) := by
      unfold parityOn
      have hcard : (Finset.univ.filter (fun z : S => (x z.1).val = 1)).card =
          (S.filter (fun z => (x z).val = 1)).card := by
        refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
        · intro z hz; exact Finset.mem_filter.mpr ⟨z.2, (Finset.mem_filter.mp hz).2⟩
        · intro z₁ _ z₂ _ h; exact Subtype.ext h
        · intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzS, hxz⟩
          exact ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩, rfl⟩
      rw [hcard]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun z hz => h1 ⟨z, hz⟩, by simp [h2]⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun z => h1 z.1 z.2, by simpa using h2⟩
    by_cases h : (∀ z ∈ S, (x z).val < 2) ∧ parityOn S x = true
    · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc), ite_eq_left_iff.mpr (fun hc => absurd h hc)]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) h), ite_eq_right_iff.mpr (fun hc => absurd hc h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hxy)]
    by_cases hout : ∀ z, z ∉ S → x z = y z
    · rw [ite_eq_left_iff.mpr (fun h => absurd hout h)]
      have hne : (fun z : S => x z.1) ≠ (fun z : S => y z.1) := by
        intro h; apply hxy; funext z
        by_cases hz : z ∈ S
        · exact congr_fun h ⟨z, hz⟩
        · exact hout z hz
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hout)]

private lemma embedOp_onSiteProj_singleton_apply (L R q : ℕ) (z₀ : Site L) (x y : Config (Site L) q) :
    embedOp ({z₀} : Finset (Site L)) (onSiteProj L R q {z₀}) x y =
      if x = y then
        if (if isQubitSite L R z₀ then (x z₀).val < 2 else (x z₀).val = 0) then 0 else 1
      else 0 := by
  unfold embedOp onSiteProj
  simp only [Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    have htriv : ∀ z, z ∉ ({z₀} : Finset (Site L)) → x z = x z := fun _ _ => rfl
    rw [ite_eq_left_iff.mpr (fun h => absurd htriv h)]
    simp only [↓reduceIte]
    have hiff : (∀ z : ({z₀} : Finset (Site L)), if isQubitSite L R z.1 then (x z.1).val < 2 else (x z.1).val = 0) ↔
        (if isQubitSite L R z₀ then (x z₀).val < 2 else (x z₀).val = 0) := by
      constructor
      · intro h; exact h ⟨z₀, Finset.mem_singleton_self z₀⟩
      · intro h z; rw [Finset.mem_singleton.mp z.2]; exact h
    by_cases h : if isQubitSite L R z₀ then (x z₀).val < 2 else (x z₀).val = 0
    · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc), ite_eq_left_iff.mpr (fun hc => absurd h hc)]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) h), ite_eq_right_iff.mpr (fun hc => absurd hc h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hxy)]
    by_cases hout : ∀ z, z ∉ ({z₀} : Finset (Site L)) → x z = y z
    · rw [ite_eq_left_iff.mpr (fun h => absurd hout h)]
      have hne : (fun z : ({z₀} : Finset (Site L)) => x z.1) ≠ (fun z => y z.1) := by
        intro h; apply hxy; funext z
        by_cases hz : z = z₀
        · subst hz; exact congr_fun h ⟨z, Finset.mem_singleton_self z⟩
        · exact hout z (by simp [hz])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hout)]

private lemma diag_commute {α : Type*} [Fintype α] [DecidableEq α] (d₁ d₂ : α → ℂ) :
    Matrix.of (fun x y => if x = y then d₁ x else 0) * Matrix.of (fun x y => if x = y then d₂ x else 0) =
    Matrix.of (fun x y => if x = y then d₂ x else 0) * Matrix.of (fun x y => if x = y then d₁ x else 0) := by
  ext x y; simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h; simp [mul_comm]
    · simp [h]
  · intro z _ hz; simp [hz.symm]
  · intro h; exact absurd (Finset.mem_univ x) h
  · intro z _ hz; simp [hz.symm]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma diag_commute_xStar {L q : ℕ} (hq : 2 ≤ q) (S : Finset (Site L)) (hS : S.Nonempty)
    (d : Config (Site L) q → ℂ)
    (hinv : ∀ x : Config (Site L) q, (∀ z ∈ S, (x z).val < 2) → d (flipSites hq S x) = d x) :
    Matrix.of (fun x y => if x = y then d x else 0) * embedOp S (xStarProj hq S) =
    embedOp S (xStarProj hq S) * Matrix.of (fun x y => if x = y then d x else 0) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp only [↓reduceIte, embedOp_xStarProj_apply hq S hS]
    by_cases hv : (∀ z ∈ S, (x z).val < 2) ∧ (∀ z ∈ S, (y z).val < 2)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hv h)]
      by_cases h1 : x = y
      · subst h1; simp [mul_comm]
      · by_cases h2 : y = flipSites hq S x
        · subst h2; rw [hinv x hv.1]; simp [h1, mul_comm]
        · simp [h1, h2]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]; simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ y) h
  · intro z _ hz; simp [hz.symm]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma xStar_commute_xStar {L q : ℕ} (hq : 2 ≤ q)
    (S₁ S₂ : Finset (Site L)) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    embedOp S₁ (xStarProj hq S₁) * embedOp S₂ (xStarProj hq S₂) =
    embedOp S₂ (xStarProj hq S₂) * embedOp S₁ (xStarProj hq S₁) := by
  have hlt_flip : ∀ (S T : Finset (Site L)) (x : Config (Site L) q),
      (∀ z ∈ T, (flipSites hq S x z).val < 2) ↔ (∀ z ∈ T, (x z).val < 2) := by
    intro S T x
    constructor <;> intro h z hz
    · have hz' := h z hz; unfold flipSites at hz'
      split_ifs at hz'
      · exact (swap01_lt_two_iff hq (x z)).mp hz'
      · exact hz'
    · unfold flipSites; split_ifs
      · exact (swap01_lt_two_iff hq (x z)).mpr (h z hz)
      · exact h z hz
  have hmul_eval : ∀ (A B : Finset (Site L)) (hA : A.Nonempty) (hB : B.Nonempty) (x y : Config (Site L) q),
      (embedOp A (xStarProj hq A) * embedOp B (xStarProj hq B)) x y =
      if (∀ z ∈ A ∪ B, (x z).val < 2) ∧ (∀ z ∈ A ∪ B, (y z).val < 2) then
        (1 / 4 : ℂ) *
        ((if y = x then 1 else 0) -
         (if y = flipSites hq A x then 1 else 0) -
         (if y = flipSites hq B x then 1 else 0) +
         (if y = flipSites hq A (flipSites hq B x) then 1 else 0))
      else 0 := by
    intro A B hA hB x y
    simp only [Matrix.mul_apply, embedOp_xStarProj_apply hq A hA, embedOp_xStarProj_apply hq B hB]
    have hneA : (∀ z ∈ A, (x z).val < 2) → flipSites hq A x ≠ x := by
      intro hx h; rcases hA with ⟨z₀, hz₀⟩
      have := congr_fun h z₀; simp [flipSites, hz₀] at this
      exact swap01_ne_self_of_lt_two hq (hx z₀ hz₀) this
    have hneB : ∀ u, (∀ z ∈ B, (u z).val < 2) → flipSites hq B u ≠ u := by
      intro u hu h; rcases hB with ⟨z₀, hz₀⟩
      have := congr_fun h z₀; simp [flipSites, hz₀] at this
      exact swap01_ne_self_of_lt_two hq (hu z₀ hz₀) this
    by_cases hv : (∀ z ∈ A ∪ B, (x z).val < 2) ∧ (∀ z ∈ A ∪ B, (y z).val < 2)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hv h)]
      have hxA : ∀ z ∈ A, (x z).val < 2 := fun z hz => hv.1 z (Finset.mem_union_left B hz)
      have hxB : ∀ z ∈ B, (x z).val < 2 := fun z hz => hv.1 z (Finset.mem_union_right A hz)
      have hyB : ∀ z ∈ B, (y z).val < 2 := fun z hz => hv.2 z (Finset.mem_union_right A hz)
      have hfxA : ∀ z ∈ A, (flipSites hq A x z).val < 2 := (hlt_flip A A x).mpr hxA
      have hfxB : ∀ z ∈ B, (flipSites hq A x z).val < 2 := (hlt_flip A B x).mpr hxB
      rw [Finset.sum_eq_add x (flipSites hq A x) (hneA hxA).symm]
      · have hA1 : (if (∀ z ∈ A, (x z).val < 2) ∧ (∀ z ∈ A, (x z).val < 2) then
            if x = x then (1 / 2 : ℂ) else if x = flipSites hq A x then (-1 / 2 : ℂ) else 0 else 0) = (1 / 2 : ℂ) := by
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hxA, hxA⟩ h)]; simp
        have hA2 : (if (∀ z ∈ A, (x z).val < 2) ∧ (∀ z ∈ A, (flipSites hq A x z).val < 2) then
            if x = flipSites hq A x then (1 / 2 : ℂ) else if flipSites hq A x = flipSites hq A x then (-1 / 2 : ℂ) else 0 else 0) = (-1 / 2 : ℂ) := by
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hxA, hfxA⟩ h)]; simp [(hneA hxA).symm]
        have hB1 : (if (∀ z ∈ B, (x z).val < 2) ∧ (∀ z ∈ B, (y z).val < 2) then
            if x = y then (1 / 2 : ℂ) else if y = flipSites hq B x then (-1 / 2 : ℂ) else 0 else 0) =
            (if y = x then (1 / 2 : ℂ) else if y = flipSites hq B x then (-1 / 2 : ℂ) else 0) := by
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hxB, hyB⟩ h)]; simp [eq_comm]
        have hB2 : (if (∀ z ∈ B, (flipSites hq A x z).val < 2) ∧ (∀ z ∈ B, (y z).val < 2) then
            if flipSites hq A x = y then (1 / 2 : ℂ) else if y = flipSites hq B (flipSites hq A x) then (-1 / 2 : ℂ) else 0 else 0) =
            (if y = flipSites hq A x then (1 / 2 : ℂ) else if y = flipSites hq A (flipSites hq B x) then (-1 / 2 : ℂ) else 0) := by
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hfxB, hyB⟩ h), flipSites_comm hq B A x]; simp [eq_comm]
        rw [hA1, hA2, hB1, hB2]
        have hdisj1 : ¬(y = x ∧ y = flipSites hq B x) := fun ⟨h1, h2⟩ => hneB x hxB (h2.symm.trans h1)
        have hdisj2 : ¬(y = flipSites hq A x ∧ y = flipSites hq A (flipSites hq B x)) := fun ⟨h1, h2⟩ => by
          have hne := hneB (flipSites hq A x) hfxB
          rw [flipSites_comm] at hne
          exact hne (h2.symm.trans h1)
        have hcomb : ∀ (p₁ p₂ p₃ p₄ : Prop) [Decidable p₁] [Decidable p₂] [Decidable p₃] [Decidable p₄],
            ¬(p₁ ∧ p₃) → ¬(p₂ ∧ p₄) →
            (1 / 2 : ℂ) * (if p₁ then (1 / 2 : ℂ) else if p₃ then (-1 / 2 : ℂ) else 0) +
            (-1 / 2 : ℂ) * (if p₂ then (1 / 2 : ℂ) else if p₄ then (-1 / 2 : ℂ) else 0) =
            (1 / 4 : ℂ) * ((if p₁ then 1 else 0) - (if p₂ then 1 else 0) - (if p₃ then 1 else 0) + (if p₄ then 1 else 0)) := by
          intro p₁ p₂ p₃ p₄ _ _ _ _ hd1 hd2
          by_cases h1 : p₁ <;> by_cases h2 : p₂ <;> by_cases h3 : p₃ <;> by_cases h4 : p₄ <;>
          simp only [h1, h2, h3, h4, ↓reduceIte] <;>
          first | exact False.elim (hd1 ⟨h1, h3⟩) | exact False.elim (hd2 ⟨h2, h4⟩) | ring
        exact hcomb (y = x) (y = flipSites hq A x) (y = flipSites hq B x) (y = flipSites hq A (flipSites hq B x)) hdisj1 hdisj2
      · intro u _ ⟨hu1, hu2⟩
        have h1 : x ≠ u := fun h => hu1 h.symm
        simp [h1, hu2]
      · intro h; exact absurd (Finset.mem_univ x) h
      · intro h; exact absurd (Finset.mem_univ (flipSites hq A x)) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hu : (∀ z ∈ A, (x z).val < 2) ∧ (∀ z ∈ A, (u z).val < 2) ∧
                    (∀ z ∈ B, (u z).val < 2) ∧ (∀ z ∈ B, (y z).val < 2)
      · by_cases h1 : x = u
        · subst h1
          by_cases h2 : y = x
          · subst h2; exfalso; apply hv; exact ⟨fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact hu.1 z h; exact hu.2.2.1 z h, fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact hu.1 z h; exact hu.2.2.1 z h⟩
          · by_cases h3 : y = flipSites hq B x
            · subst h3; exfalso; apply hv
              refine ⟨fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact hu.1 z h; exact hu.2.2.1 z h,
                      fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact (hlt_flip B A x).mpr hu.1 z h; exact hu.2.2.2 z h⟩
            · simp [Ne.symm h2, h3]
        · by_cases h2 : u = flipSites hq A x
          · subst h2
            have hxB : ∀ z ∈ B, (x z).val < 2 := (hlt_flip A B x).mp hu.2.2.1
            by_cases h3 : flipSites hq A x = y
            · subst h3; exfalso; apply hv
              refine ⟨fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact hu.1 z h; exact hxB z h,
                      fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact hu.2.1 z h; exact hu.2.2.2 z h⟩
            · by_cases h4 : y = flipSites hq B (flipSites hq A x)
              · subst h4; exfalso; apply hv
                refine ⟨fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact hu.1 z h; exact hxB z h,
                        fun z hz => by rcases Finset.mem_union.mp hz with h | h; exact (hlt_flip B A _).mpr hu.2.1 z h; exact hu.2.2.2 z h⟩
              · simp [h3, h4]
          · simp [h1, h2]
      · simp only [not_and_or] at hu
        rcases hu with h | h | h | h
        · rw [ite_eq_right_iff.mpr (fun hm => False.elim (h hm.1)), zero_mul]
        · rw [ite_eq_right_iff.mpr (fun hm => False.elim (h hm.2)), zero_mul]
        · have h0 : (if (∀ z ∈ B, (u z).val < 2) ∧ (∀ z ∈ B, (y z).val < 2) then
              if u = y then (1 / 2 : ℂ) else if y = flipSites hq B u then (-1 / 2 : ℂ) else 0 else 0) = 0 :=
            ite_eq_right_iff.mpr (fun hm => False.elim (h hm.1))
          rw [h0, mul_zero]
        · have h0 : (if (∀ z ∈ B, (u z).val < 2) ∧ (∀ z ∈ B, (y z).val < 2) then
              if u = y then (1 / 2 : ℂ) else if y = flipSites hq B u then (-1 / 2 : ℂ) else 0 else 0) = 0 :=
            ite_eq_right_iff.mpr (fun hm => False.elim (h hm.2))
          rw [h0, mul_zero]
  ext x y
  rw [hmul_eval S₁ S₂ hS₁ hS₂ x y, hmul_eval S₂ S₁ hS₂ hS₁ x y, Finset.union_comm S₁ S₂, flipSites_comm hq S₁ S₂]
  split_ifs <;> ring

private lemma isInterval_card_le (geom : Geometry) (L R : ℕ) (I : Finset (Fin L))
    (hI : IsInterval geom L R I) : I.card ≤ R := by
  cases geom
  · rcases hI with ⟨a, ha, rfl⟩
    let f : Fin R → Fin L := fun k => ⟨a + k.val, by omega⟩
    have hsub : Finset.univ.filter (fun x : Fin L => a ≤ x.val ∧ x.val < a + R) ⊆ Finset.univ.image f := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      exact Finset.mem_image.mpr ⟨⟨x.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  · rcases hI with ⟨a, ha, rfl⟩
    by_cases hL0 : L = 0
    · subst hL0; simp
    · let f : Fin R → Fin L := fun k => ⟨(a + k.val) % L, Nat.mod_lt _ (by omega)⟩
      have hsub : Finset.univ.filter (fun x : Fin L => ∃ k < R, x.val = (a + k) % L) ⊆ Finset.univ.image f := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk, hxk⟩
        exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, Fin.ext hxk.symm⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

set_option maxHeartbeats 800000 in
theorem thm_1_1_sharpness_proof (geom : Geometry) (q L R : ℕ)
    (hq : 2 ≤ q) (hR : 1 ≤ R) (hL : 10 * R ≤ L) :
    ∃ (H : AdmissibleHam geom L q 2 1) (P : SpinOp (Site L) q) (D : ℕ),
      1 ≤ D ∧
      HasGappedBand H.toMatrix P 0 0 1 D ∧
      (∃ ψ₁ : Config (Site L) q → ℂ, vecNormSq ψ₁ = 1 ∧ H.toMatrix.mulVec ψ₁ = ψ₁) ∧
      (∀ X ∈ H.terms, IsOrthProj (H.termOp X)) ∧
      (∀ X ∈ H.terms, ∀ Y ∈ H.terms,
        embedOp X (H.termOp X) * embedOp Y (H.termOp Y) =
        embedOp Y (H.termOp Y) * embedOp X (H.termOp X)) ∧
      (∀ Q : Finset (Site L), IsSquare geom L R Q → IsCorrectable P Q) ∧
      (Real.log 2 / 100) * ((L : ℝ) / (R : ℝ)) ^ 2 ≤ Real.log (D : ℝ) := by
  let N := numBlks L R
  have hN2 : 2 ≤ N := numBlks_ge_two hR hL
  have hLpos : 0 < L := by omega
  -- Construct the three disjoint families of supports
  let siteTerms : Finset (Finset (Site L)) := Finset.univ.image (fun z : Site L => ({z} : Finset (Site L)))
  let faceTerms : Finset (Finset (Site L)) :=
    Finset.univ.image (fun p : (Fin N × Fin N) × (Fin (R + 1) × Fin (R + 1)) =>
      faceSupp L R p.1.1 p.1.2 p.2.1 p.2.2)
  let starTerms : Finset (Finset (Site L)) :=
    Finset.univ.image (fun p : (Fin N × Fin N) × (Fin R × Fin (R + 2)) =>
      starSupp L R p.1.1 p.1.2 p.2.1 p.2.2)
  have hdisj_sf : Disjoint siteTerms faceTerms := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h1 with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, heq⟩
    exact faceSupp_ne_singleton L R bx by_ fi fj z heq
  have hdisj_ss : Disjoint siteTerms starTerms := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h1 with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨⟨bx, by_⟩, ⟨si, sj⟩⟩, _, heq⟩
    exact starSupp_ne_singleton L R bx by_ si sj z heq
  have hdisj_fs : Disjoint faceTerms starTerms := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨⟨bx', by_'⟩, ⟨si, sj⟩⟩, _, heq⟩
    exact faceSupp_ne_starSupp L R bx by_ bx' by_' fi fj si sj heq.symm
  let allTerms : Finset (Finset (Site L)) := siteTerms ∪ faceTerms ∪ starTerms
  let localOp : (X : Finset (Site L)) → SpinOp X q := fun X =>
    if X ∈ siteTerms then onSiteProj L R q X
    else if X ∈ faceTerms then zFaceProj L q X
    else xStarProj hq X
  have hnonempty : ∀ X ∈ allTerms, X.Nonempty := by
    intro X hX
    rcases Finset.mem_union.mp hX with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨z, _, rfl⟩; exact Finset.singleton_nonempty z
      · rcases Finset.mem_image.mp h2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
        exact ⟨blkSite L R bx by_ ⟨2 * fi.val + 1, by omega⟩ ⟨2 * fj.val, by omega⟩,
               (mem_faceSupp_iff _ _ _ _ _ _ _).mpr (Or.inl rfl)⟩
    · rcases Finset.mem_image.mp h3 with ⟨⟨⟨bx, by_⟩, ⟨si, sj⟩⟩, _, rfl⟩
      exact ⟨blkSite L R bx by_ ⟨2 * si.val + 1, by omega⟩ ⟨2 * sj.val, by omega⟩,
             (mem_starSupp_iff _ _ _ _ _ _ _).mpr (Or.inl rfl)⟩
  have hdiam : ∀ X ∈ allTerms, DiamLe geom L 2 X := by
    intro X hX
    rcases Finset.mem_union.mp hX with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨z, _, rfl⟩
        intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; cases geom <;> simp [distL1, coordDist]
      · rcases Finset.mem_image.mp h2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
        exact diamLe_two_of_dist_one geom L (faceCenter L R bx by_ fi fj) _ (fun x hx => (Finset.mem_filter.mp hx).2.2)
    · rcases Finset.mem_image.mp h3 with ⟨⟨⟨bx, by_⟩, ⟨si, sj⟩⟩, _, rfl⟩
      exact diamLe_two_of_dist_one geom L (starCenter L R bx by_ si sj) _ (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hproj_local : ∀ X ∈ allTerms, IsOrthProj (localOp X) := by
    intro X hX
    dsimp only [localOp]
    split_ifs with h1 h2
    · exact onSiteProj_isOrthProj L R q X
    · exact zFaceProj_isOrthProj L q X
    · exact xStarProj_isOrthProj hq X (hnonempty X hX)
  let H : AdmissibleHam geom L q 2 1 := {
    terms := allTerms
    termOp := localOp
    nonempty := hnonempty
    diam_le := hdiam
    hermitian := fun X hX => (hproj_local X hX).1
    norm_le := fun X hX => isOrthProj_opNormLe_one (hproj_local X hX)
  }
  -- Pairwise commutation of all embedded terms
  have hcomm_terms : ∀ X ∈ H.terms, ∀ Y ∈ H.terms,
      embedOp X (H.termOp X) * embedOp Y (H.termOp Y) =
      embedOp Y (H.termOp Y) * embedOp X (H.termOp X) := by
    -- Helper: express siteTerms and faceTerms as diagonal matrices
    have hsite_diag : ∀ z : Site L,
        embedOp ({z} : Finset (Site L)) (localOp {z}) =
        Matrix.of (fun x y => if x = y then
          (if (if isQubitSite L R z then (x z).val < 2 else (x z).val = 0) then (0 : ℂ) else 1) else 0) := by
      intro z
      have hz : ({z} : Finset (Site L)) ∈ siteTerms := Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
      ext x y; dsimp only [localOp]; rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
      exact embedOp_onSiteProj_singleton_apply L R q z x y
    have hface_diag : ∀ bx by_ fi fj,
        embedOp (faceSupp L R bx by_ fi fj) (localOp (faceSupp L R bx by_ fi fj)) =
        Matrix.of (fun x y => if x = y then
          (if (∀ z ∈ faceSupp L R bx by_ fi fj, (x z).val < 2) ∧ parityOn (faceSupp L R bx by_ fi fj) x = true then (1 : ℂ) else 0) else 0) := by
      intro bx by_ fi fj
      have hf : faceSupp L R bx by_ fi fj ∈ faceTerms :=
        Finset.mem_image.mpr ⟨((bx, by_), (fi, fj)), Finset.mem_univ _, rfl⟩
      have hns : faceSupp L R bx by_ fi fj ∉ siteTerms := Finset.disjoint_right.mp hdisj_sf hf
      ext x y; dsimp only [localOp]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hns), ite_eq_left_iff.mpr (fun h => absurd hf h)]
      exact embedOp_zFaceProj_apply L q _ x y
    have hstar_eq : ∀ bx by_ si sj,
        embedOp (starSupp L R bx by_ si sj) (localOp (starSupp L R bx by_ si sj)) =
        embedOp (starSupp L R bx by_ si sj) (xStarProj hq (starSupp L R bx by_ si sj)) := by
      intro bx by_ si sj
      have hs : starSupp L R bx by_ si sj ∈ starTerms :=
        Finset.mem_image.mpr ⟨((bx, by_), (si, sj)), Finset.mem_univ _, rfl⟩
      have hns : starSupp L R bx by_ si sj ∉ siteTerms := Finset.disjoint_right.mp hdisj_ss hs
      have hnf : starSupp L R bx by_ si sj ∉ faceTerms := Finset.disjoint_right.mp hdisj_fs hs
      dsimp only [localOp]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hns), ite_eq_right_iff.mpr (fun h => absurd h hnf)]
    have hsite_star : ∀ z bx by_ si sj,
        embedOp ({z} : Finset (Site L)) (localOp {z}) *
        embedOp (starSupp L R bx by_ si sj) (localOp (starSupp L R bx by_ si sj)) =
        embedOp (starSupp L R bx by_ si sj) (localOp (starSupp L R bx by_ si sj)) *
        embedOp ({z} : Finset (Site L)) (localOp {z}) := by
      intro z bx by_ si sj
      rw [hsite_diag z, hstar_eq bx by_ si sj]
      refine diag_commute_xStar hq _ (hnonempty _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((bx, by_), (si, sj)), Finset.mem_univ _, rfl⟩))) _ ?_
      intro x hx
      by_cases hzS : z ∈ starSupp L R bx by_ si sj
      · have hqz : isQubitSite L R z := (Finset.mem_filter.mp hzS).2.1
        have hlt : (flipSites hq (starSupp L R bx by_ si sj) x z).val < 2 ↔ (x z).val < 2 := by
          simp only [flipSites, hzS, ↓reduceIte]; exact swap01_lt_two_iff hq (x z)
        simp [hqz, hlt]
      · simp [flipSites, hzS]
    have hface_star : ∀ bx by_ fi fj bx' by_' si sj,
        embedOp (faceSupp L R bx by_ fi fj) (localOp (faceSupp L R bx by_ fi fj)) *
        embedOp (starSupp L R bx' by_' si sj) (localOp (starSupp L R bx' by_' si sj)) =
        embedOp (starSupp L R bx' by_' si sj) (localOp (starSupp L R bx' by_' si sj)) *
        embedOp (faceSupp L R bx by_ fi fj) (localOp (faceSupp L R bx by_ fi fj)) := by
      intro bx by_ fi fj bx' by_' si sj
      rw [hface_diag, hstar_eq]
      refine diag_commute_xStar hq _ (hnonempty _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((bx', by_'), (si, sj)), Finset.mem_univ _, rfl⟩))) _ ?_
      intro x hx
      have hlt_iff : (∀ z ∈ faceSupp L R bx by_ fi fj, (flipSites hq (starSupp L R bx' by_' si sj) x z).val < 2) ↔
          (∀ z ∈ faceSupp L R bx by_ fi fj, (x z).val < 2) := by
        constructor <;> intro h z hz
        · have hz' := h z hz; unfold flipSites at hz'
          split_ifs at hz'
          · exact (swap01_lt_two_iff hq (x z)).mp hz'
          · exact hz'
        · unfold flipSites; split_ifs
          · exact (swap01_lt_two_iff hq (x z)).mpr (h z hz)
          · exact h z hz
      have hpar : parityOn (faceSupp L R bx by_ fi fj) (flipSites hq (starSupp L R bx' by_' si sj) x) =
          parityOn (faceSupp L R bx by_ fi fj) x := by
        rw [parityOn_flipSites hq _ _ x (fun z hz => hx z (Finset.mem_inter.mp hz).2)]
        have heven := faceSupp_inter_starSupp_even L R bx by_ bx' by_' fi fj si sj
        simp [heven]
      have hcond_iff : ((∀ z ∈ faceSupp L R bx by_ fi fj, (flipSites hq (starSupp L R bx' by_' si sj) x z).val < 2) ∧
          parityOn (faceSupp L R bx by_ fi fj) (flipSites hq (starSupp L R bx' by_' si sj) x) = true) ↔
          ((∀ z ∈ faceSupp L R bx by_ fi fj, (x z).val < 2) ∧ parityOn (faceSupp L R bx by_ fi fj) x = true) := by
        rw [hlt_iff, hpar]
      by_cases hc : (∀ z ∈ faceSupp L R bx by_ fi fj, (x z).val < 2) ∧ parityOn (faceSupp L R bx by_ fi fj) x = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond_iff.mpr hc) h), ite_eq_left_iff.mpr (fun h => absurd hc h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond_iff.mp h) hc), ite_eq_right_iff.mpr (fun h => absurd h hc)]
    intro X hX Y hY
    change embedOp X (localOp X) * embedOp Y (localOp Y) = embedOp Y (localOp Y) * embedOp X (localOp X)
    rcases Finset.mem_union.mp hX with hX12 | hX3 <;>
    rcases Finset.mem_union.mp hY with hY12 | hY3
    · rcases Finset.mem_union.mp hX12 with hX1 | hX2 <;>
      rcases Finset.mem_union.mp hY12 with hY1 | hY2
      · rcases Finset.mem_image.mp hX1 with ⟨z₁, _, rfl⟩
        rcases Finset.mem_image.mp hY1 with ⟨z₂, _, rfl⟩
        rw [hsite_diag, hsite_diag]; exact diag_commute _ _
      · rcases Finset.mem_image.mp hX1 with ⟨z₁, _, rfl⟩
        rcases Finset.mem_image.mp hY2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
        rw [hsite_diag, hface_diag]; exact diag_commute _ _
      · rcases Finset.mem_image.mp hX2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
        rcases Finset.mem_image.mp hY1 with ⟨z₂, _, rfl⟩
        rw [hface_diag, hsite_diag]; exact diag_commute _ _
      · rcases Finset.mem_image.mp hX2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
        rcases Finset.mem_image.mp hY2 with ⟨⟨⟨bx', by_'⟩, ⟨fi', fj'⟩⟩, _, rfl⟩
        rw [hface_diag, hface_diag]; exact diag_commute _ _
    · rcases Finset.mem_image.mp hY3 with ⟨⟨⟨bx', by_'⟩, ⟨si, sj⟩⟩, _, rfl⟩
      rcases Finset.mem_union.mp hX12 with hX1 | hX2
      · rcases Finset.mem_image.mp hX1 with ⟨z₁, _, rfl⟩; exact hsite_star _ _ _ _ _
      · rcases Finset.mem_image.mp hX2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩; exact hface_star _ _ _ _ _ _ _ _
    · rcases Finset.mem_image.mp hX3 with ⟨⟨⟨bx', by_'⟩, ⟨si, sj⟩⟩, _, rfl⟩
      rcases Finset.mem_union.mp hY12 with hY1 | hY2
      · rcases Finset.mem_image.mp hY1 with ⟨z₁, _, rfl⟩; exact (hsite_star _ _ _ _ _).symm
      · rcases Finset.mem_image.mp hY2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩; exact (hface_star _ _ _ _ _ _ _ _).symm
    · rcases Finset.mem_image.mp hX3 with ⟨⟨⟨bx, by_⟩, ⟨si, sj⟩⟩, _, rfl⟩
      rcases Finset.mem_image.mp hY3 with ⟨⟨⟨bx', by_'⟩, ⟨si', sj'⟩⟩, _, rfl⟩
      rw [hstar_eq, hstar_eq]
      exact xStar_commute_xStar hq _ _ (hnonempty _ hX) (hnonempty _ hY)
  -- Explicit orthonormal ground-space basis Ψ_α and ground projector P = ∑ α, |Ψ_α⟩⟨Ψ_α|
  let K : ℕ := Fintype.card (IntPot L R)
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K := Fintype.card_pos_iff.mpr ⟨fun _ _ _ => false⟩
    exact_mod_cast this
  let Ψ : LogBits L R → Config (Site L) q → ℂ := fun α x =>
    if ∃ φ : IntPot L R, fullCoboundary hq α φ = x then ((Real.sqrt (K : ℝ) : ℂ)⁻¹) else 0
  have hΨ_ortho : ∀ α β : LogBits L R, vecInner (Ψ α) (Ψ β) = if α = β then 1 else 0 := by
    intro α β
    unfold vecInner
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte]
      have hterm : ∀ x : Config (Site L) q,
          star (Ψ α x) * Ψ α x =
          if ∃ φ : IntPot L R, fullCoboundary hq α φ = x then ((K : ℂ)⁻¹) else 0 := by
        intro x; dsimp only [Ψ]
        split_ifs
        · have h1 : (Real.sqrt (K : ℝ) : ℂ) * (Real.sqrt (K : ℝ) : ℂ) = (K : ℂ) := by
            have : (Real.sqrt (K : ℝ) : ℂ) * (Real.sqrt (K : ℝ) : ℂ) = ((Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) : ℝ) : ℂ) := by
              push_cast; rfl
            rw [this, Real.mul_self_sqrt hKpos.le]; norm_cast
          have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
          have hsne : (Real.sqrt (K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hKpos).ne'
          rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
          field_simp [hKne, hsne]
          rw [sq, h1]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun x : Config (Site L) q => ∃ φ : IntPot L R, fullCoboundary hq α φ = x)).card = K := by
        refine (Finset.card_bij (fun φ _ => fullCoboundary hq α φ) ?_ ?_ ?_).symm
        · intro φ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨φ, rfl⟩⟩
        · intro φ₁ _ φ₂ _ heq; exact (fullCoboundary_inj hq heq).2
        · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨φ, rfl⟩
          exact ⟨φ, Finset.mem_univ _, rfl⟩
      rw [hcard]
      exact mul_inv_cancel₀ (by exact_mod_cast hKpos.ne')
    · simp only [hαβ, ↓reduceIte]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      dsimp only [Ψ]
      split_ifs with h1 h2
      · rcases h1 with ⟨φ₁, h1⟩; rcases h2 with ⟨φ₂, h2⟩
        exact absurd (fullCoboundary_inj hq (h1.trans h2.symm)).1 hαβ
      · simp
      · simp
      · simp
  let P : SpinOp (Site L) q := ∑ α : LogBits L R, ketBra (Ψ α) (Ψ α)
  have hP_proj : IsOrthProj P := by
    refine ⟨?_, ?_⟩
    · dsimp only [P]; rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl (fun α _ => (ketBra_isHermitian (Ψ α)).eq)
    · dsimp only [P]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.mul_sum, Finset.sum_eq_single α]
      · ext x y; simp only [Matrix.mul_apply, ketBra, Matrix.of_apply]
        have : ∑ z, Ψ α x * star (Ψ α z) * (Ψ α z * star (Ψ α y)) = (Ψ α x * star (Ψ α y)) * vecInner (Ψ α) (Ψ α) := by
          unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
        rw [this, hΨ_ortho α α]; simp
      · intro β _ hβα
        ext x y; simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.zero_apply]
        have : ∑ z, Ψ α x * star (Ψ α z) * (Ψ β z * star (Ψ β y)) = (Ψ α x * star (Ψ β y)) * vecInner (Ψ α) (Ψ β) := by
          unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
        rw [this, hΨ_ortho α β, ite_eq_right_iff.mpr (fun h => absurd h.symm hβα), mul_zero]
      · intro h; exact absurd (Finset.mem_univ α) h
  let D : ℕ := 2 ^ (N * N)
  have hD_ge1 : 1 ≤ D := Nat.one_le_two_pow
  have hP_trace : P.trace = (D : ℂ) := by
    dsimp only [P]; rw [Matrix.trace_sum]
    have h1 : ∀ α : LogBits L R, (ketBra (Ψ α) (Ψ α)).trace = 1 := by
      intro α; unfold Matrix.trace Matrix.diag ketBra; simp only [Matrix.of_apply]
      have : ∑ x, Ψ α x * star (Ψ α x) = vecInner (Ψ α) (Ψ α) := by
        unfold vecInner; refine Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      rw [this, hΨ_ortho α α]; simp
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (LogBits L R) = D := by
      simp [LogBits, D, N, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
  -- Characterize exact ground states: (∀ X ∈ H.terms, (embedOp X (H.termOp X)) *ᵥ v = 0) ↔ P *ᵥ v = v
  have hterm_ann_Ψ : ∀ X ∈ H.terms, ∀ α : LogBits L R,
      (embedOp X (H.termOp X)).mulVec (Ψ α) = 0 := by
    intro X hX α
    funext x
    change (embedOp X (localOp X)).mulVec (Ψ α) x = 0
    rcases Finset.mem_union.mp hX with hX12 | hX3
    · rcases Finset.mem_union.mp hX12 with hX1 | hX2
      · rcases Finset.mem_image.mp hX1 with ⟨z, _, rfl⟩
        have hz : ({z} : Finset (Site L)) ∈ siteTerms := Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
        simp only [Matrix.mulVec, dotProduct, localOp, hz, ↓reduceIte, embedOp_onSiteProj_singleton_apply]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          by_cases hmem : ∃ φ : IntPot L R, fullCoboundary hq α φ = x
          · rcases hmem with ⟨φ, rfl⟩
            have hv := fullCoboundary_valid hq α φ z
            rw [ite_eq_left_iff.mpr (fun h => absurd hv h), zero_mul]
          · simp [Ψ, hmem]
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      · rcases Finset.mem_image.mp hX2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
        have hf : faceSupp L R bx by_ fi fj ∈ faceTerms :=
          Finset.mem_image.mpr ⟨((bx, by_), (fi, fj)), Finset.mem_univ _, rfl⟩
        have hns : faceSupp L R bx by_ fi fj ∉ siteTerms := Finset.disjoint_right.mp hdisj_sf hf
        simp only [Matrix.mulVec, dotProduct, localOp, hns, hf, ↓reduceIte, embedOp_zFaceProj_apply]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          by_cases hmem : ∃ φ : IntPot L R, fullCoboundary hq α φ = x
          · rcases hmem with ⟨φ, rfl⟩
            have hc := fullCoboundary_closed hq α φ bx by_ fi fj
            simp [hc]
          · simp [Ψ, hmem]
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
    · rcases Finset.mem_image.mp hX3 with ⟨⟨⟨bx, by_⟩, ⟨si, sj⟩⟩, _, rfl⟩
      have hs : starSupp L R bx by_ si sj ∈ starTerms :=
        Finset.mem_image.mpr ⟨((bx, by_), (si, sj)), Finset.mem_univ _, rfl⟩
      have hns : starSupp L R bx by_ si sj ∉ siteTerms := Finset.disjoint_right.mp hdisj_ss hs
      have hnf : starSupp L R bx by_ si sj ∉ faceTerms := Finset.disjoint_right.mp hdisj_fs hs
      have hneS := hnonempty _ hX
      simp only [Matrix.mulVec, dotProduct, localOp, hns, hnf, ↓reduceIte,
        embedOp_xStarProj_apply hq _ hneS]
      by_cases hvx : ∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2
      · have hne : flipSites hq (starSupp L R bx by_ si sj) x ≠ x := by
          intro h; rcases hneS with ⟨z₀, hz₀⟩
          have := congr_fun h z₀; simp [flipSites, hz₀] at this
          exact swap01_ne_self_of_lt_two hq (hvx z₀ hz₀) this
        have hvf : ∀ z ∈ starSupp L R bx by_ si sj, (flipSites hq (starSupp L R bx by_ si sj) x z).val < 2 := by
          intro z hz; simp only [flipSites, hz, ↓reduceIte]; exact (swap01_lt_two_iff hq (x z)).mpr (hvx z hz)
        rw [Finset.sum_eq_add x (flipSites hq (starSupp L R bx by_ si sj) x) hne.symm]
        · have ht1 : (if (∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2) ∧ (∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2) then
              if x = x then (1 / 2 : ℂ) else if x = flipSites hq (starSupp L R bx by_ si sj) x then (-1 / 2 : ℂ) else 0 else 0) = (1 / 2 : ℂ) := by
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hvx, hvx⟩ h)]; simp
          have ht2 : (if (∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2) ∧ (∀ z ∈ starSupp L R bx by_ si sj, (flipSites hq (starSupp L R bx by_ si sj) x z).val < 2) then
              if x = flipSites hq (starSupp L R bx by_ si sj) x then (1 / 2 : ℂ) else if flipSites hq (starSupp L R bx by_ si sj) x = flipSites hq (starSupp L R bx by_ si sj) x then (-1 / 2 : ℂ) else 0 else 0) = (-1 / 2 : ℂ) := by
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hvx, hvf⟩ h)]; simp [hne.symm]
          rw [ht1, ht2]
          have hΨ_eq : Ψ α (flipSites hq (starSupp L R bx by_ si sj) x) = Ψ α x := by
            dsimp only [Ψ]
            have hiff : (∃ φ : IntPot L R, fullCoboundary hq α φ = flipSites hq (starSupp L R bx by_ si sj) x) ↔
                (∃ φ : IntPot L R, fullCoboundary hq α φ = x) := by
              constructor
              · rintro ⟨φ, hφ⟩
                refine ⟨flipIntPot φ (bx, by_) si sj, ?_⟩
                rw [← flipSites_starSupp_coboundary, hφ, flipSites_invol]
              · rintro ⟨φ, hφ⟩
                refine ⟨flipIntPot φ (bx, by_) si sj, ?_⟩
                rw [← flipSites_starSupp_coboundary, hφ]
            by_cases hm : ∃ φ : IntPot L R, fullCoboundary hq α φ = x
            · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hm) h), ite_eq_left_iff.mpr (fun h => absurd hm h)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hm), ite_eq_right_iff.mpr (fun h => absurd h hm)]
          rw [hΨ_eq]; ring
        · intro y _ ⟨hy1, hy2⟩; simp [Ne.symm hy1, hy2]
        · intro h; exact absurd (Finset.mem_univ x) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero (fun y _ => ?_)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hvx h.1)), zero_mul]
  -- Prove the converse: if every term annihilates v, then P *ᵥ v = v
  have hfix_iff : ∀ v : Config (Site L) q → ℂ,
      (∀ X ∈ H.terms, (embedOp X (H.termOp X)).mulVec v = 0) ↔ P.mulVec v = v := by
    intro v
    constructor
    · intro hann
      -- 1) v vanishes off ValidCfg
      have hv_valid : ∀ x, ¬ ValidCfg L R q x → v x = 0 := by
        intro x hnv
        unfold ValidCfg at hnv; push Not at hnv
        rcases hnv with ⟨z, hz⟩
        have hmem : ({z} : Finset (Site L)) ∈ H.terms :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩))
        have hsz : ({z} : Finset (Site L)) ∈ siteTerms := Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
        have h0 := congr_fun (hann {z} hmem) x
        simp only [H, Matrix.mulVec, dotProduct, localOp, hsz, ↓reduceIte,
          embedOp_onSiteProj_singleton_apply, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single x] at h0
        · simp only [↓reduceIte] at h0
          rw [ite_eq_right_iff.mpr (fun h => absurd h hz), one_mul] at h0
          exact h0
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      -- 2) v vanishes off ClosedCfg (on ValidCfg)
      have hv_closed : ∀ x, ValidCfg L R q x → ¬ ClosedCfg L R q x → v x = 0 := by
        intro x hvx hnc
        unfold ClosedCfg at hnc; push Not at hnc
        rcases hnc with ⟨bx, by_, fi, fj, hpar⟩
        have hpar_true : parityOn (faceSupp L R bx by_ fi fj) x = true := by
          cases h : parityOn (faceSupp L R bx by_ fi fj) x <;> simp_all
        have hf : faceSupp L R bx by_ fi fj ∈ faceTerms :=
          Finset.mem_image.mpr ⟨((bx, by_), (fi, fj)), Finset.mem_univ _, rfl⟩
        have hns : faceSupp L R bx by_ fi fj ∉ siteTerms := Finset.disjoint_right.mp hdisj_sf hf
        have hmem : faceSupp L R bx by_ fi fj ∈ H.terms :=
          Finset.mem_union_left _ (Finset.mem_union_right _ hf)
        have h0 := congr_fun (hann _ hmem) x
        simp only [H, Matrix.mulVec, dotProduct, localOp, hns, hf, ↓reduceIte,
          embedOp_zFaceProj_apply, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single x] at h0
        · simp only [↓reduceIte] at h0
          have hlt : ∀ z ∈ faceSupp L R bx by_ fi fj, (x z).val < 2 := by
            intro z hz
            have hqz : isQubitSite L R z := (Finset.mem_filter.mp hz).2.1
            simpa [hqz] using hvx z
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hlt, hpar_true⟩ h), one_mul] at h0
          exact h0
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      -- 3) v is invariant under star flips on coboundary configs
      have hv_star : ∀ (α : LogBits L R) (φ : IntPot L R) bx by_ si sj,
          v (fullCoboundary hq α (flipIntPot φ (bx, by_) si sj)) = v (fullCoboundary hq α φ) := by
        intro α φ bx by_ si sj
        have hs : starSupp L R bx by_ si sj ∈ starTerms :=
          Finset.mem_image.mpr ⟨((bx, by_), (si, sj)), Finset.mem_univ _, rfl⟩
        have hns : starSupp L R bx by_ si sj ∉ siteTerms := Finset.disjoint_right.mp hdisj_ss hs
        have hnf : starSupp L R bx by_ si sj ∉ faceTerms := Finset.disjoint_right.mp hdisj_fs hs
        have hmem : starSupp L R bx by_ si sj ∈ H.terms := Finset.mem_union_right _ hs
        have hneS := hnonempty _ hmem
        set x := fullCoboundary hq α φ
        have hvx : ∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2 := by
          intro z hz
          have hqz : isQubitSite L R z := (Finset.mem_filter.mp hz).2.1
          simpa [hqz] using fullCoboundary_valid hq α φ z
        have hne : flipSites hq (starSupp L R bx by_ si sj) x ≠ x := by
          intro h; rcases hneS with ⟨z₀, hz₀⟩
          have := congr_fun h z₀; simp [flipSites, hz₀] at this
          exact swap01_ne_self_of_lt_two hq (hvx z₀ hz₀) this
        have hvf : ∀ z ∈ starSupp L R bx by_ si sj, (flipSites hq (starSupp L R bx by_ si sj) x z).val < 2 := by
          intro z hz; simp only [flipSites, hz, ↓reduceIte]; exact (swap01_lt_two_iff hq (x z)).mpr (hvx z hz)
        have h0 := congr_fun (hann _ hmem) x
        simp only [H, Matrix.mulVec, dotProduct, localOp, hns, hnf, ↓reduceIte,
          embedOp_xStarProj_apply hq _ hneS, Pi.zero_apply] at h0
        rw [Finset.sum_eq_add x (flipSites hq (starSupp L R bx by_ si sj) x) hne.symm] at h0
        · have ht1 : (if (∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2) ∧ (∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2) then
              if x = x then (1 / 2 : ℂ) else if x = flipSites hq (starSupp L R bx by_ si sj) x then (-1 / 2 : ℂ) else 0 else 0) = (1 / 2 : ℂ) := by
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hvx, hvx⟩ h)]; simp
          have ht2 : (if (∀ z ∈ starSupp L R bx by_ si sj, (x z).val < 2) ∧ (∀ z ∈ starSupp L R bx by_ si sj, (flipSites hq (starSupp L R bx by_ si sj) x z).val < 2) then
              if x = flipSites hq (starSupp L R bx by_ si sj) x then (1 / 2 : ℂ) else if flipSites hq (starSupp L R bx by_ si sj) x = flipSites hq (starSupp L R bx by_ si sj) x then (-1 / 2 : ℂ) else 0 else 0) = (-1 / 2 : ℂ) := by
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hvx, hvf⟩ h)]; simp [hne.symm]
          rw [ht1, ht2, flipSites_starSupp_coboundary] at h0
          have hsub : (1 / 2 : ℂ) * (v x - v (fullCoboundary hq α (flipIntPot φ (bx, by_) si sj))) = 0 := by
            linear_combination h0
          have h2ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
          have hdiff := (mul_eq_zero.mp hsub).resolve_left h2ne
          exact (sub_eq_zero.mp hdiff).symm
        · intro y _ ⟨hy1, hy2⟩; simp [Ne.symm hy1, hy2]
        · intro h; exact absurd (Finset.mem_univ x) h
        · intro h; exact absurd (Finset.mem_univ _) h
      -- 4) Therefore v (fullCoboundary hq α φ) = v (fullCoboundary hq α φ₀) for all φ!
      let φ₀ : IntPot L R := fun _ _ _ => false
      have hv_const : ∀ (α : LogBits L R) (φ : IntPot L R),
          v (fullCoboundary hq α φ) = v (fullCoboundary hq α φ₀) := by
        intro α φ
        -- Induct on cardinality of true entries of φ
        let supp : IntPot L R → Finset ((Fin N × Fin N) × Fin R × Fin (R + 2)) := fun ψ =>
          Finset.univ.filter (fun p => ψ p.1 p.2.1 p.2.2 = true)
        suffices ∀ n : ℕ, ∀ ψ : IntPot L R, (supp ψ).card = n →
            v (fullCoboundary hq α ψ) = v (fullCoboundary hq α φ₀) from this (supp φ).card φ rfl
        intro n
        induction n with
        | zero =>
          intro ψ h0
          have hψ : ψ = φ₀ := by
            funext blk si sj
            have hnot : (blk, si, sj) ∉ supp ψ := by
              rw [Finset.card_eq_zero.mp h0]; simp
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            cases h : ψ blk si sj <;> simp_all [φ₀]
          rw [hψ]
        | succ n ih =>
          intro ψ hn
          have hne : (supp ψ).Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨⟨⟨bx, by_⟩, si, sj⟩, hp⟩
          have hpt : ψ (bx, by_) si sj = true := (Finset.mem_filter.mp hp).2
          let ψ' := flipIntPot ψ (bx, by_) si sj
          have hsupp' : supp ψ' = (supp ψ).erase ((bx, by_), si, sj) := by
            ext ⟨blk, si', sj'⟩
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ψ', flipIntPot]
            by_cases h1 : blk = (bx, by_) ∧ si' = si ∧ sj' = sj
            · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [hpt]
            · have hne' : (blk, si', sj') ≠ ((bx, by_), si, sj) := fun h => by
                apply h1; exact ⟨congr_arg Prod.fst h, congr_arg (fun p => p.2.1) h, congr_arg (fun p => p.2.2) h⟩
              simp [h1, hne']
          have hcard' : (supp ψ').card = n := by
            rw [hsupp', Finset.card_erase_of_mem hp, hn]; omega
          rw [← hv_star α ψ bx by_ si sj]
          exact ih ψ' hcard'
      -- 5) Express v as ∑ α, c_α • Ψ α, hence P *ᵥ v = v
      have hv_span : v = ∑ α : LogBits L R, ((Real.sqrt (K : ℝ) : ℂ) * v (fullCoboundary hq α φ₀)) • Ψ α := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hvc : ValidCfg L R q x ∧ ClosedCfg L R q x
        · rcases fullCoboundary_surj hq hvc.1 hvc.2 with ⟨α₀, φ, rfl⟩
          rw [Finset.sum_eq_single α₀]
          · dsimp only [Ψ]
            have hmem : ∃ φ' : IntPot L R, fullCoboundary hq α₀ φ' = fullCoboundary hq α₀ φ := ⟨φ, rfl⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
            have hsne : (Real.sqrt (K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hKpos).ne'
            rw [hv_const α₀ φ]; field_simp [hsne]
          · intro α _ hα
            dsimp only [Ψ]
            have hnot : ¬(∃ φ' : IntPot L R, fullCoboundary hq α φ' = fullCoboundary hq α₀ φ) := by
              rintro ⟨φ', heq⟩; exact hα (fullCoboundary_inj hq heq).1
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
          · intro h; exact absurd (Finset.mem_univ α₀) h
        · have hv0 : v x = 0 := by
            by_cases hvx : ValidCfg L R q x
            · exact hv_closed x hvx (fun hc => hvc ⟨hvx, hc⟩)
            · exact hv_valid x hvx
          rw [hv0]
          symm; refine Finset.sum_eq_zero (fun α _ => ?_)
          dsimp only [Ψ]
          have hnot : ¬(∃ φ : IntPot L R, fullCoboundary hq α φ = x) := by
            rintro ⟨φ, rfl⟩; exact hvc ⟨fullCoboundary_valid hq α φ, fullCoboundary_closed hq α φ⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
      have hP_Ψ : ∀ α : LogBits L R, P.mulVec (Ψ α) = Ψ α := by
        intro α
        dsimp only [P]; rw [Matrix.sum_mulVec, Finset.sum_eq_single α]
        · rw [ketBra_mulVec, hΨ_ortho α α]; simp
        · intro β _ hβα; rw [ketBra_mulVec, hΨ_ortho β α, ite_eq_right_iff.mpr (fun h => absurd h hβα), zero_smul]
        · intro h; exact absurd (Finset.mem_univ α) h
      conv_lhs => rw [hv_span]
      rw [Matrix.mulVec_sum]
      conv_rhs => rw [hv_span]
      refine Finset.sum_congr rfl (fun α _ => by rw [Matrix.mulVec_smul, hP_Ψ α])
    · intro hPv X hX
      rw [← hPv]
      dsimp only [P]
      rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero (fun α _ => ?_)
      rw [ketBra_mulVec, Matrix.mulVec_smul, hterm_ann_Ψ X hX α, smul_zero]
  -- Apply the general commuting-projector list lemma to H.terms.toList!
  let termList : List (SpinOp (Site L) q) := H.terms.toList.map (fun X => embedOp X (H.termOp X))
  have htl_proj : ∀ A ∈ termList, IsOrthProj A := by
    intro A hA
    rcases List.mem_map.mp hA with ⟨X, hX, rfl⟩
    exact embedOp_isOrthProj X (hproj_local X (Finset.mem_toList.mp hX))
  have htl_comm : ∀ A ∈ termList, ∀ B ∈ termList, A * B = B * A := by
    intro A hA B hB
    rcases List.mem_map.mp hA with ⟨X, hX, rfl⟩
    rcases List.mem_map.mp hB with ⟨Y, hY, rfl⟩
    exact hcomm_terms X (Finset.mem_toList.mp hX) Y (Finset.mem_toList.mp hY)
  have htl_sum : termList.sum = H.toMatrix := by
    simp only [termList, AdmissibleHam.toMatrix, Finset.sum_eq_multiset_sum]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  obtain ⟨hPprod_proj, hPprod_ann, hPprod_gap, hPprod_fix⟩ :=
    list_one_sub_prod_props termList htl_proj htl_comm
  set P_prod := (termList.map (fun A => 1 - A)).prod
  have hP_eq : P = P_prod := by
    apply isOrthProj_eq_of_fix_iff hP_proj hPprod_proj
    intro v
    rw [← hfix_iff v, hPprod_fix v]
    constructor
    · intro h A hA
      rcases List.mem_map.mp hA with ⟨X, hX, rfl⟩
      exact h X (Finset.mem_toList.mp hX)
    · intro h X hX
      exact h _ (List.mem_map.mpr ⟨X, Finset.mem_toList.mpr hX, rfl⟩)
  -- Deduce HasGappedBand H.toMatrix P 0 0 1 D
  have hH_herm : H.toMatrix.IsHermitian := by
    unfold AdmissibleHam.toMatrix
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun X hX => (embedOp_isOrthProj X (hproj_local X hX)).1.eq)
  have hHP_zero : H.toMatrix * P = 0 := by
    rw [hP_eq, ← htl_sum]
    have hsum_mul : ∀ l : List (SpinOp (Site L) q), (∀ A ∈ l, A * P_prod = 0) → l.sum * P_prod = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons A tl ih =>
        rw [List.sum_cons, add_mul, hl A (by simp), zero_add]
        exact ih (fun B hB => hl B (by simp [hB]))
    exact hsum_mul termList hPprod_ann
  have hPH_zero : P * H.toMatrix = 0 := by
    have ht := congr_arg Matrix.conjTranspose hHP_zero
    rwa [Matrix.conjTranspose_mul, hP_proj.1.eq, hH_herm.eq, Matrix.conjTranspose_zero] at ht
  have hBand : HasGappedBand H.toMatrix P 0 0 1 D := by
    refine ⟨hD_ge1, hH_herm, hP_proj, by rw [hHP_zero, hPH_zero], hP_trace, ?_, ?_, ?_⟩
    · unfold MatrixLe; rw [hPH_zero, Matrix.zero_mul]; simp; exact Matrix.PosSemidef.zero
    · unfold MatrixLe; rw [hPH_zero, Matrix.zero_mul]; simp; exact Matrix.PosSemidef.zero
    · -- (0 + 0 + 1) • (1 - P) ≤ (1 - P) * H * (1 - P)
      have h1mP_H : (1 - P) * H.toMatrix * (1 - P) = H.toMatrix := by
        rw [sub_mul, one_mul, hPH_zero, sub_zero, mul_sub, mul_one, hHP_zero, sub_zero]
      rw [h1mP_H, zero_add, zero_add, Complex.ofReal_one, one_smul, hP_eq, ← htl_sum]
      exact hPprod_gap
  -- Explicit excited eigenvector ψ₁ at energy 1: flip unused site (0, 0) of Ψ_0 from 0 to 1!
  let z₀ : Site L := (⟨0, hLpos⟩, ⟨0, hLpos⟩)
  have hz₀_not_qubit : ¬ isQubitSite L R z₀ := by
    intro h
    rcases h.2.2 with ⟨h1, _⟩ | ⟨_, h2, _, _⟩
    · simp [z₀] at h1
    · simp [z₀] at h2
  let α₀ : LogBits L R := fun _ => false
  let ψ₁ : Config (Site L) q → ℂ := fun x => Ψ α₀ (flipSites hq {z₀} x)
  have hψ₁ : vecNormSq ψ₁ = 1 ∧ H.toMatrix.mulVec ψ₁ = ψ₁ := by
    let eFlip : Config (Site L) q ≃ Config (Site L) q := {
      toFun := flipSites hq {z₀}
      invFun := flipSites hq {z₀}
      left_inv := flipSites_invol hq {z₀}
      right_inv := flipSites_invol hq {z₀}
    }
    have hnorm : vecNormSq ψ₁ = 1 := by
      have h1 : vecNormSq ψ₁ = vecNormSq (Ψ α₀) := by
        unfold vecNormSq ψ₁; exact Equiv.sum_comp eFlip (fun x => ‖Ψ α₀ x‖ ^ 2)
      rw [h1]
      have h2 : (vecNormSq (Ψ α₀) : ℂ) = vecInner (Ψ α₀) (Ψ α₀) := (vecInner_self _).symm
      rw [hΨ_ortho α₀ α₀] at h2; simp only [↓reduceIte] at h2
      exact_mod_cast h2
    have heig : H.toMatrix.mulVec ψ₁ = ψ₁ := by
      unfold AdmissibleHam.toMatrix
      rw [Matrix.sum_mulVec]
      have hz₀_mem : ({z₀} : Finset (Site L)) ∈ H.terms :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z₀, Finset.mem_univ _, rfl⟩))
      rw [Finset.sum_eq_single ({z₀} : Finset (Site L))]
      · -- The on-site term at {z₀} acts as 1 on ψ₁
        funext x
        have hsz : ({z₀} : Finset (Site L)) ∈ siteTerms := Finset.mem_image.mpr ⟨z₀, Finset.mem_univ _, rfl⟩
        simp only [H, Matrix.mulVec, dotProduct, localOp, hsz, ↓reduceIte,
          embedOp_onSiteProj_singleton_apply]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, hz₀_not_qubit]
          by_cases hmem : ∃ φ : IntPot L R, fullCoboundary hq α₀ φ = flipSites hq {z₀} x
          · rcases hmem with ⟨φ, hφ⟩
            have h0 : (flipSites hq {z₀} x z₀).val = 0 := by
              rw [← hφ]; simpa [hz₀_not_qubit] using fullCoboundary_valid hq α₀ φ z₀
            have h1 : (x z₀).val = 1 := by
              have hinv : x z₀ = swap01 hq (flipSites hq {z₀} x z₀) := by
                have := congr_fun (flipSites_invol hq {z₀} x) z₀
                simpa [flipSites] using this.symm
              rw [hinv]; unfold swap01; simp [h0]
            have hne0 : ¬((x z₀).val = 0) := by omega
            simp [hne0]
          · simp [ψ₁, Ψ, hmem]
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      · -- Every other term X ∈ H.terms has z₀ ∉ X, so it commutes with eFlip and annihilates ψ₁!
        intro X hX hXne
        have hz₀_not_X : z₀ ∉ X := by
          intro hmemX
          rcases Finset.mem_union.mp hX with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨z, _, rfl⟩
              rw [Finset.mem_singleton.mp hmemX] at hXne; exact hXne rfl
            · rcases Finset.mem_image.mp h2 with ⟨⟨⟨bx, by_⟩, ⟨fi, fj⟩⟩, _, rfl⟩
              exact hz₀_not_qubit (Finset.mem_filter.mp hmemX).2.1
          · rcases Finset.mem_image.mp h3 with ⟨⟨⟨bx, by_⟩, ⟨si, sj⟩⟩, _, rfl⟩
            exact hz₀_not_qubit (Finset.mem_filter.mp hmemX).2.1
        have hcomm_flip : ∀ x y : Config (Site L) q,
            embedOp X (H.termOp X) x (flipSites hq {z₀} y) =
            embedOp X (H.termOp X) (flipSites hq {z₀} x) y := by
          intro x y
          unfold embedOp; simp only [Matrix.of_apply]
          have hcond : (∀ z, z ∉ X → x z = flipSites hq {z₀} y z) ↔
              (∀ z, z ∉ X → flipSites hq {z₀} x z = y z) := by
            constructor <;> intro h z hz
            · by_cases hzz : z = z₀
              · subst hzz; have h1 := h z₀ hz; simp only [flipSites, Finset.mem_singleton_self, ↓reduceIte] at h1 ⊢
                rw [h1, swap01_invol]
              · have h1 := h z hz; simp [flipSites, hzz] at h1 ⊢; exact h1
            · by_cases hzz : z = z₀
              · subst hzz; have h1 := h z₀ hz; simp only [flipSites, Finset.mem_singleton_self, ↓reduceIte] at h1 ⊢
                rw [← h1, swap01_invol]
              · have h1 := h z hz; simp [flipSites, hzz] at h1 ⊢; exact h1
          have hxX : (fun z : X => flipSites hq {z₀} x z.1) = fun z : X => x z.1 := by
            funext z; simp [flipSites, show z.1 ≠ z₀ from fun h => hz₀_not_X (h ▸ z.2)]
          have hyX : (fun z : X => flipSites hq {z₀} y z.1) = fun z : X => y z.1 := by
            funext z; simp [flipSites, show z.1 ≠ z₀ from fun h => hz₀_not_X (h ▸ z.2)]
          by_cases hc : ∀ z, z ∉ X → flipSites hq {z₀} x z = y z
          · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond.mpr hc) h),
                ite_eq_left_iff.mpr (fun h => absurd hc h), hxX, hyX]
          · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond.mp h) hc),
                ite_eq_right_iff.mpr (fun h => absurd h hc)]
        funext x
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← Equiv.sum_comp eFlip]
        have hterm : ∀ y, embedOp X (H.termOp X) x (eFlip y) * ψ₁ (eFlip y) =
            embedOp X (H.termOp X) (flipSites hq {z₀} x) y * Ψ α₀ y := by
          intro y
          dsimp only [eFlip, Equiv.coe_fn_mk, ψ₁]
          rw [hcomm_flip, flipSites_invol]
        simp_rw [hterm]
        exact congr_fun (hterm_ann_Ψ X hX α₀) (flipSites hq {z₀} x)
      · intro h; exact absurd hz₀_mem h
    exact ⟨hnorm, heig⟩
  -- Exact R × R square correctability on BOTH openGrid and torus!
  have hCorr : ∀ Q : Finset (Site L), IsSquare geom L R Q → IsCorrectable P Q := by
    intro Q hQ O
    rcases hQ with ⟨I₁, I₂, hI₁, hI₂, rfl⟩
    have hc₁ : I₁.card ≤ R := isInterval_card_le geom L R I₁ hI₁
    have hc₂ : I₂.card ≤ R := isInterval_card_le geom L R I₂ hI₂
    -- For every block (bx, by_), pick a missing horizontal-edge row j_* and column i_*!
    have hmiss_row : ∀ by_ : Fin N, ∃ j : Fin (R + 2),
        (⟨by_.val * (2 * R + 3) + 2 * j.val, by
          have h1 : by_.val * (2 * R + 3) + 2 * j.val < (by_.val + 1) * (2 * R + 3) := by
            rw [add_mul, one_mul]; omega
          exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right _ by_.isLt) (numBlks_mul_le L R))⟩ : Fin L) ∉ I₂ := by
      intro by_
      let g : Fin (R + 2) → Fin L := fun j => ⟨by_.val * (2 * R + 3) + 2 * j.val, by
        have h1 : by_.val * (2 * R + 3) + 2 * j.val < (by_.val + 1) * (2 * R + 3) := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right _ by_.isLt) (numBlks_mul_le L R))⟩
      have hginj : Function.Injective g := fun j₁ j₂ h => Fin.ext (by have := congr_arg Fin.val h; dsimp [g] at this; omega)
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image g ⊆ I₂ := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact hall j
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hmiss_col : ∀ bx : Fin N, ∃ i : Fin (R + 1),
        (⟨bx.val * (2 * R + 3) + (2 * i.val + 1), by
          have h1 : bx.val * (2 * R + 3) + (2 * i.val + 1) < (bx.val + 1) * (2 * R + 3) := by
            rw [add_mul, one_mul]; omega
          exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right _ bx.isLt) (numBlks_mul_le L R))⟩ : Fin L) ∉ I₁ := by
      intro bx
      let g : Fin (R + 1) → Fin L := fun i => ⟨bx.val * (2 * R + 3) + (2 * i.val + 1), by
        have h1 : bx.val * (2 * R + 3) + (2 * i.val + 1) < (bx.val + 1) * (2 * R + 3) := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right _ bx.isLt) (numBlks_mul_le L R))⟩
      have hginj : Function.Injective g := fun i₁ i₂ h => Fin.ext (by have := congr_arg Fin.val h; dsimp [g] at this; omega)
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image g ⊆ I₁ := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hall i
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hle
      omega
    choose jStar hjStar using hmiss_row
    choose iStar hiStar using hmiss_col
    set M := embedOp (I₁ ×ˢ I₂) O
    -- Step A: Off-diagonal matrix elements ⟨Ψ α, M Ψ β⟩ = 0 for α ≠ β via logical Z along row jStar!
    have hoff : ∀ α β : LogBits L R, α ≠ β → vecInner (Ψ α) (M.mulVec (Ψ β)) = 0 := by
      intro α β hαβ
      have hex : ∃ blk : Fin N × Fin N, α blk ≠ β blk := by
        by_contra hall; push Not at hall; exact hαβ (funext hall)
      rcases hex with ⟨⟨bx, by_⟩, hblk⟩
      let hLine : Finset (Site L) := Finset.univ.image (fun i : Fin (R + 1) =>
        blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * (jStar by_).val, by omega⟩)
      have hLine_disj : ∀ z ∈ hLine, z ∉ I₁ ×ˢ I₂ := by
        intro z hz hm
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        exact hjStar by_ (Finset.mem_product.mp hm).2
      -- Parity of fullCoboundary γ φ along hLine equals γ (bx, by_)!
      have hpar_cob : ∀ (γ : LogBits L R) (φ : IntPot L R),
          parityOn hLine (fullCoboundary hq γ φ) = γ (bx, by_) := by
        intro γ φ
        let f : Fin (R + 1) → Site L := fun i =>
          blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * (jStar by_).val, by omega⟩
        have hfinj : Function.Injective f := fun i₁ i₂ h => Fin.ext (by
          have := congr_arg (fun p : Site L => p.1.val) h; dsimp [f, blkSite] at this; omega)
        -- Induct on k ≤ R + 1: parity of first k edges equals extPot γ φ (bx, by_) ⟨k, _⟩ (jStar by_)
        have hind : ∀ k : ℕ, (hk : k ≤ R + 1) →
            decide (((Finset.univ.filter (fun i : Fin (R + 1) => i.val < k ∧
              (fullCoboundary hq γ φ (f i)).val = 1)).card) % 2 = 1) =
            extPot γ φ (bx, by_) ⟨k, by omega⟩ (jStar by_) := by
          intro k
          induction k with
          | zero =>
            intro hk
            have hempty : Finset.univ.filter (fun i : Fin (R + 1) => i.val < 0 ∧ (fullCoboundary hq γ φ (f i)).val = 1) = ∅ := by
              ext i; simp
            rw [hempty]; simp [extPot]
          | succ k ih =>
            intro hk
            let iK : Fin (R + 1) := ⟨k, by omega⟩
            have hsplit : Finset.univ.filter (fun i : Fin (R + 1) => i.val < k + 1 ∧ (fullCoboundary hq γ φ (f i)).val = 1) =
                (Finset.univ.filter (fun i : Fin (R + 1) => i.val < k ∧ (fullCoboundary hq γ φ (f i)).val = 1)) ∪
                (if (fullCoboundary hq γ φ (f iK)).val = 1 then {iK} else ∅) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases hval : (fullCoboundary hq γ φ (f iK)).val = 1
              · simp only [hval, ↓reduceIte, Finset.mem_singleton]
                constructor
                · rintro ⟨h1, h2⟩
                  by_cases hlt : i.val < k
                  · left; exact ⟨hlt, h2⟩
                  · right; exact Fin.ext (by dsimp only [iK]; omega)
                · rintro (⟨h1, h2⟩ | rfl)
                  · exact ⟨by omega, h2⟩
                  · exact ⟨by dsimp only [iK]; omega, hval⟩
              · simp only [hval, ↓reduceIte, Finset.notMem_empty, or_false]
                constructor
                · rintro ⟨h1, h2⟩
                  have hne : i ≠ iK := fun heq => hval (heq ▸ h2)
                  have : i.val ≠ k := fun heq => hne (Fin.ext heq)
                  exact ⟨by omega, h2⟩
                · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            have hcard : (Finset.univ.filter (fun i : Fin (R + 1) => i.val < k + 1 ∧ (fullCoboundary hq γ φ (f i)).val = 1)).card =
                (Finset.univ.filter (fun i : Fin (R + 1) => i.val < k ∧ (fullCoboundary hq γ φ (f i)).val = 1)).card +
                (if (fullCoboundary hq γ φ (f iK)).val = 1 then 1 else 0) := by
              rw [hsplit]
              by_cases hval : (fullCoboundary hq γ φ (f iK)).val = 1
              · simp only [hval, ↓reduceIte]
                rw [Finset.card_union_of_disjoint]
                · simp
                · rw [Finset.disjoint_right]; intro x hx; rw [Finset.mem_singleton.mp hx]; simp [iK]
              · simp [hval]
            rw [hcard]
            have hih := ih (by omega)
            have hfk : decide ((fullCoboundary hq γ φ (f iK)).val = 1) =
                xor (extPot γ φ (bx, by_) ⟨k, by omega⟩ (jStar by_))
                    (extPot γ φ (bx, by_) ⟨k + 1, by omega⟩ (jStar by_)) := by
              have hval_eq : (fullCoboundary hq γ φ (f iK)).val =
                  (bitToFin hq (xor (extPot γ φ (bx, by_) ⟨k, by omega⟩ (jStar by_))
                                    (extPot γ φ (bx, by_) ⟨k + 1, by omega⟩ (jStar by_)))).val :=
                congr_arg Fin.val (fullCoboundary_hor hq γ φ bx by_ iK (jStar by_))
              rw [hval_eq]
              cases xor (extPot γ φ (bx, by_) ⟨k, by omega⟩ (jStar by_)) (extPot γ φ (bx, by_) ⟨k + 1, by omega⟩ (jStar by_)) <;>
                simp [bitToFin]
            set a := (Finset.univ.filter (fun i : Fin (R + 1) => i.val < k ∧ (fullCoboundary hq γ φ (f i)).val = 1)).card
            by_cases ha : a % 2 = 1 <;> by_cases hv : (fullCoboundary hq γ φ (f iK)).val = 1 <;>
            · simp only [ha, hv, ↓reduceIte] at hih hfk ⊢
              rw [← hih] at hfk
              cases hres : extPot γ φ (bx, by_) ⟨k + 1, by omega⟩ (jStar by_) <;>
              (rw [hres] at hfk; simp at hfk ⊢; try omega)
        have hfull : (hLine.filter (fun z => (fullCoboundary hq γ φ z).val = 1)).card =
            (Finset.univ.filter (fun i : Fin (R + 1) => i.val < R + 1 ∧ (fullCoboundary hq γ φ (f i)).val = 1)).card := by
          refine (Finset.card_bij (fun i _ => f i) ?_ ?_ ?_).symm
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hi).2.2⟩
          · intro i₁ _ i₂ _ h; exact hfinj h
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzL, hz1⟩
            rcases Finset.mem_image.mp hzL with ⟨i, _, rfl⟩
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, hz1⟩, rfl⟩
        unfold parityOn
        rw [hfull, hind (R + 1) le_rfl]
        simp [extPot]
      -- Now every (x, y) term in ⟨Ψ α, M Ψ β⟩ vanishes!
      unfold vecInner Matrix.mulVec dotProduct
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      by_cases hx : ∃ φ₁, fullCoboundary hq α φ₁ = x
      · by_cases hy : ∃ φ₂, fullCoboundary hq β φ₂ = y
        · rcases hx with ⟨φ₁, rfl⟩; rcases hy with ⟨φ₂, rfl⟩
          have hM0 : M (fullCoboundary hq α φ₁) (fullCoboundary hq β φ₂) = 0 := by
            dsimp only [M, embedOp, Matrix.of_apply]
            have hnot : ¬(∀ z, z ∉ I₁ ×ˢ I₂ → fullCoboundary hq α φ₁ z = fullCoboundary hq β φ₂ z) := by
              intro hall
              have hpar_eq : parityOn hLine (fullCoboundary hq α φ₁) = parityOn hLine (fullCoboundary hq β φ₂) := by
                unfold parityOn
                have hfilt : hLine.filter (fun z => (fullCoboundary hq α φ₁ z).val = 1) =
                    hLine.filter (fun z => (fullCoboundary hq β φ₂ z).val = 1) :=
                  Finset.filter_congr (fun z hz => by rw [hall z (hLine_disj z hz)])
                rw [hfilt]
              rw [hpar_cob α φ₁, hpar_cob β φ₂] at hpar_eq
              exact hblk hpar_eq
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
          dsimp only
          rw [hM0, zero_mul, mul_zero]
        · simp [Ψ, hy]
      · simp [Ψ, hx]
    -- Step B: Diagonal matrix elements ⟨Ψ α, M Ψ α⟩ are independent of α via logical X along column iStar!
    have hdiag : ∀ α : LogBits L R, vecInner (Ψ α) (M.mulVec (Ψ α)) = vecInner (Ψ α₀) (M.mulVec (Ψ α₀)) := by
      intro α
      let flipBlks : Finset (Fin N × Fin N) := Finset.univ.filter (fun blk => α blk ≠ α₀ blk)
      let vCols : Finset (Site L) := flipBlks.biUnion (fun blk =>
        Finset.univ.image (fun j : Fin (R + 2) =>
          blkSite L R blk.1 blk.2 ⟨2 * (iStar blk.1).val + 1, by omega⟩ ⟨2 * j.val, by omega⟩))
      have hvCols_disj : ∀ z ∈ vCols, z ∉ I₁ ×ˢ I₂ := by
        intro z hz hm
        rcases Finset.mem_biUnion.mp hz with ⟨blk, _, hz'⟩
        rcases Finset.mem_image.mp hz' with ⟨j, _, rfl⟩
        exact hiStar blk.1 (Finset.mem_product.mp hm).1
      -- Action of flipSites hq vCols on fullCoboundary hq α₀ φ: gives fullCoboundary hq α (shiftPot φ)!
      let shiftPot : IntPot L R → IntPot L R := fun φ blk si sj =>
        if blk ∈ flipBlks ∧ (iStar blk.1).val < si.val + 1 then !(φ blk si sj) else φ blk si sj
      have hshift_invol : ∀ φ : IntPot L R, shiftPot (shiftPot φ) = φ := by
        intro φ; funext blk si sj; dsimp only [shiftPot]; split_ifs <;> simp
      have hflip_cob : ∀ φ : IntPot L R,
          flipSites hq vCols (fullCoboundary hq α₀ φ) = fullCoboundary hq α (shiftPot φ) := by
        intro φ
        have hext_shift : ∀ blk i j,
            extPot α (shiftPot φ) blk i j =
            if blk ∈ flipBlks ∧ (iStar blk.1).val < i.val then !(extPot α₀ φ blk i j)
            else extPot α₀ φ blk i j := by
          intro blk i j
          unfold extPot; dsimp only [shiftPot]
          by_cases h0 : i.val = 0
          · have hnot : ¬(blk ∈ flipBlks ∧ (iStar blk.1).val < i.val) := by omega
            simp [h0]
          · by_cases hlt : i.val < R + 1
            · have heq : (i.val - 1) + 1 = i.val := by omega
              simp only [h0, hlt, ↓reduceDIte, heq]
            · have him : i.val = R + 1 := by omega
              have hlt_iStar : (iStar blk.1).val < i.val := by omega
              simp only [h0, hlt, ↓reduceDIte, hlt_iStar, and_true]
              by_cases hmem : blk ∈ flipBlks
              · simp only [hmem, ↓reduceIte]
                have hne : α blk ≠ α₀ blk := (Finset.mem_filter.mp hmem).2
                cases h1 : α blk <;> cases h2 : α₀ blk <;> simp_all
              · simp only [hmem, ↓reduceIte]
                have heq : α blk = α₀ blk := by
                  by_contra hne; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                exact heq
        funext z
        by_cases hz : isQubitSite L R z
        · let bx : Fin N := ⟨z.1.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.1⟩
          let by_ : Fin N := ⟨z.2.val / (2 * R + 3), (Nat.div_lt_iff_lt_mul (blkSide_pos R)).mpr hz.2.1⟩
          have hu_lt : z.1.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
          have hv_lt : z.2.val % (2 * R + 3) < (2 * R + 3) := Nat.mod_lt _ (blkSide_pos R)
          have hz_eq : z = blkSite L R bx by_ ⟨z.1.val % (2 * R + 3), hu_lt⟩ ⟨z.2.val % (2 * R + 3), hv_lt⟩ := by
            apply Prod.ext <;> apply Fin.ext <;> dsimp only [blkSite, bx, by_]
            · rw [Nat.mul_comm]; exact (Nat.div_add_mod z.1.val ((2 * R + 3))).symm
            · rw [Nat.mul_comm]; exact (Nat.div_add_mod z.2.val ((2 * R + 3))).symm
          rcases hz.2.2 with ⟨hu_odd, hv_even⟩ | ⟨hu_even, hu_pos, hu_lt2, hv_odd⟩
          · let i : Fin (R + 1) := ⟨z.1.val % (2 * R + 3) / 2, by omega⟩
            let j : Fin (R + 2) := ⟨z.2.val % (2 * R + 3) / 2, by omega⟩
            have hz_hor : z = blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ :=
              hz_eq.trans (blkSite_eq_of_val (by dsimp only [i]; omega) (by dsimp only [j]; omega))
            rw [hz_hor]
            unfold flipSites
            rw [fullCoboundary_hor, fullCoboundary_hor, hext_shift, hext_shift]
            have hmem_iff : blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ ∈ vCols ↔
                (bx, by_) ∈ flipBlks ∧ i = iStar bx := by
              simp only [vCols, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨bx', by_'⟩, hblk, j', heq⟩
                have h1 := congr_arg (fun p : Site L => p.1.val / (2 * R + 3)) heq
                have h2 := congr_arg (fun p : Site L => p.2.val / (2 * R + 3)) heq
                have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) heq
                rw [blkSite_fst_div, blkSite_fst_div] at h1
                rw [blkSite_snd_div, blkSite_snd_div] at h2
                rw [blkSite_fst_mod, blkSite_fst_mod] at h3
                dsimp only at h3
                have hbx' : bx' = bx := Fin.ext h1
                have hby' : by_' = by_ := Fin.ext h2
                subst hbx'; subst hby'
                exact ⟨hblk, Fin.ext (by omega)⟩
              · rintro ⟨hblk, hi_eq⟩
                exact ⟨(bx, by_), hblk, j, blkSite_eq_of_val (by dsimp only; rw [hi_eq]) rfl⟩
            by_cases hmem : blkSite L R bx by_ ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ ∈ vCols
            · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), swap01_bitToFin]
              rcases hmem_iff.mp hmem with ⟨hblk, hi_eq⟩
              have h1 : ¬((iStar bx).val < i.val) := by rw [hi_eq]; omega
              have h2 : (iStar bx).val < i.val + 1 := by rw [hi_eq]; omega
              simp only [hblk, h1, h2, true_and, and_false, ↓reduceIte]
              congr 1; exact not_xor_right _ _
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)]
              by_cases hblk : (bx, by_) ∈ flipBlks
              · have hne : i ≠ iStar bx := fun h => hmem (hmem_iff.mpr ⟨hblk, h⟩)
                have hne_val : i.val ≠ (iStar bx).val := fun h => hne (Fin.ext h)
                have hiff_lt : ((iStar bx).val < i.val) ↔ ((iStar bx).val < i.val + 1) := by omega
                by_cases hlt : (iStar bx).val < i.val
                · have hlt' := hiff_lt.mp hlt
                  simp only [hblk, hlt, hlt', and_self, ↓reduceIte]
                  congr 1; exact (xor_not_not _ _).symm
                · have hlt' : ¬((iStar bx).val < i.val + 1) := fun h => hlt (hiff_lt.mpr h)
                  simp only [hblk, hlt, hlt', and_false, ↓reduceIte]
              · simp only [hblk, false_and, ↓reduceIte]
          · let i : Fin R := ⟨z.1.val % (2 * R + 3) / 2 - 1, by omega⟩
            let j : Fin (R + 1) := ⟨z.2.val % (2 * R + 3) / 2, by omega⟩
            have hz_vert : z = blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩ :=
              hz_eq.trans (blkSite_eq_of_val (by dsimp only [i]; omega) (by dsimp only [j]; omega))
            rw [hz_vert]
            have hnot_v : blkSite L R bx by_ ⟨2 * (i.val + 1), by omega⟩ ⟨2 * j.val + 1, by omega⟩ ∉ vCols := by
              intro hm
              rcases Finset.mem_biUnion.mp hm with ⟨blk, _, hm'⟩
              rcases Finset.mem_image.mp hm' with ⟨j', _, heq⟩
              have h3 := congr_arg (fun p : Site L => p.1.val % (2 * R + 3)) heq
              rw [blkSite_fst_mod, blkSite_fst_mod] at h3; dsimp only at h3; omega
            unfold flipSites
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_v), fullCoboundary_vert, fullCoboundary_vert,
                hext_shift, hext_shift]
            by_cases hcond : (bx, by_) ∈ flipBlks ∧ (iStar bx).val < i.val + 1
            · simp only [hcond]
              congr 1; exact (xor_not_not _ _).symm
            · simp only [hcond, ↓reduceIte]
        · have hnot_v : z ∉ vCols := by
            intro hm
            rcases Finset.mem_biUnion.mp hm with ⟨blk, _, hm'⟩
            rcases Finset.mem_image.mp hm' with ⟨j, _, rfl⟩
            exact hz (horEdge_isQubit L R blk.1 blk.2 (iStar blk.1) j)
          simp [flipSites, hnot_v, fullCoboundary, hz]
      have hΨ_shift : ∀ x : Config (Site L) q, Ψ α (flipSites hq vCols x) = Ψ α₀ x := by
        intro x
        dsimp only [Ψ]
        have hiff : (∃ φ : IntPot L R, fullCoboundary hq α φ = flipSites hq vCols x) ↔
            (∃ φ : IntPot L R, fullCoboundary hq α₀ φ = x) := by
          constructor
          · rintro ⟨φ, hφ⟩
            refine ⟨shiftPot φ, ?_⟩
            have h1 := hflip_cob (shiftPot φ)
            rw [hshift_invol, hφ] at h1
            have h2 := congr_arg (flipSites hq vCols) h1
            rwa [flipSites_invol, flipSites_invol] at h2
          · rintro ⟨φ, rfl⟩
            exact ⟨shiftPot φ, (hflip_cob φ).symm⟩
        by_cases hm : ∃ φ : IntPot L R, fullCoboundary hq α₀ φ = x
        · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hm) h), ite_eq_left_iff.mpr (fun h => absurd hm h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hm), ite_eq_right_iff.mpr (fun h => absurd h hm)]
      have hM_inv : ∀ x y : Config (Site L) q,
          M (flipSites hq vCols x) (flipSites hq vCols y) = M x y := by
        intro x y
        dsimp only [M, embedOp, Matrix.of_apply]
        have hcond : (∀ z, z ∉ I₁ ×ˢ I₂ → flipSites hq vCols x z = flipSites hq vCols y z) ↔
            (∀ z, z ∉ I₁ ×ˢ I₂ → x z = y z) := by
          constructor <;> intro h z hz
          · have h1 := h z hz; unfold flipSites at h1
            by_cases hzv : z ∈ vCols
            · simp only [hzv, ↓reduceIte] at h1
              have h2 := congr_arg (swap01 hq) h1
              rwa [swap01_invol, swap01_invol] at h2
            · simpa [hzv] using h1
          · unfold flipSites; rw [h z hz]
        have hxQ : (fun z : (I₁ ×ˢ I₂) => flipSites hq vCols x z.1) = fun z => x z.1 := by
          funext z; simp [flipSites, show z.1 ∉ vCols from fun hm => hvCols_disj z.1 hm z.2]
        have hyQ : (fun z : (I₁ ×ˢ I₂) => flipSites hq vCols y z.1) = fun z => y z.1 := by
          funext z; simp [flipSites, show z.1 ∉ vCols from fun hm => hvCols_disj z.1 hm z.2]
        by_cases hc : ∀ z, z ∉ I₁ ×ˢ I₂ → x z = y z
        · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond.mpr hc) h),
              ite_eq_left_iff.mpr (fun h => absurd hc h), hxQ, hyQ]
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond.mp h) hc),
              ite_eq_right_iff.mpr (fun h => absurd h hc)]
      let eV : Config (Site L) q ≃ Config (Site L) q := {
        toFun := flipSites hq vCols
        invFun := flipSites hq vCols
        left_inv := flipSites_invol hq vCols
        right_inv := flipSites_invol hq vCols
      }
      unfold vecInner Matrix.mulVec dotProduct
      rw [← Equiv.sum_comp eV]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [eV, Equiv.coe_fn_mk]
      rw [hΨ_shift x]
      congr 1
      rw [← Equiv.sum_comp eV]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp only [eV, Equiv.coe_fn_mk]
      rw [hM_inv x y, hΨ_shift y]
    -- Step C: Assemble P * M * P = c • P with c = ⟨Ψ α₀, M Ψ α₀⟩!
    let c : ℂ := vecInner (Ψ α₀) (M.mulVec (Ψ α₀))
    refine ⟨c, ?_⟩
    have hPMP : P * M * P = ∑ α : LogBits L R, ∑ β : LogBits L R,
        (vecInner (Ψ α) (M.mulVec (Ψ β))) • ketBra (Ψ α) (Ψ β) := by
      dsimp only [P]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      ext x y
      simp only [Matrix.mul_apply, ketBra, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have h1 : ∑ z, (∑ w, Ψ α x * star (Ψ α w) * M w z) * (Ψ β z * star (Ψ β y)) =
          (Ψ α x * star (Ψ β y)) * vecInner (Ψ α) (M.mulVec (Ψ β)) := by
        unfold vecInner Matrix.mulVec dotProduct
        rw [Finset.mul_sum]
        have hswap : ∑ z, (∑ w, Ψ α x * star (Ψ α w) * M w z) * (Ψ β z * star (Ψ β y)) =
            ∑ w, ∑ z, Ψ α x * star (Ψ α w) * M w z * (Ψ β z * star (Ψ β y)) := by
          trans (∑ z, ∑ w, Ψ α x * star (Ψ α w) * M w z * (Ψ β z * star (Ψ β y)))
          · exact Finset.sum_congr rfl (fun z _ => Finset.sum_mul _ _ _)
          · exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => by ring)
      rw [h1]; ring
    rw [hPMP]
    dsimp only [P]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Finset.sum_eq_single α]
    · rw [hdiag α]
    · intro β _ hβα; rw [hoff α β (Ne.symm hβα), zero_smul]
    · intro h; exact absurd (Finset.mem_univ α) h
  -- Log degeneracy lower bound: (log 2 / 100) * (L / R)^2 ≤ log D = N^2 * log 2!
  have hlog : (Real.log 2 / 100) * ((L : ℝ) / (R : ℝ)) ^ 2 ≤ Real.log (D : ℝ) := by
    have hD_cast : (D : ℝ) = (2 : ℝ) ^ (N * N) := by dsimp only [D]; push_cast; rfl
    rw [hD_cast, Real.log_pow]
    have hL_nat : L ≤ 10 * R * N := L_le_ten_R_numBlks hR hL
    have hL_real : (L : ℝ) ≤ 10 * (R : ℝ) * (N : ℝ) := by exact_mod_cast hL_nat
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hdiv : (L : ℝ) / (R : ℝ) ≤ 10 * (N : ℝ) := by
      rw [div_le_iff₀ hRpos]; linarith
    have hdiv_nn : 0 ≤ (L : ℝ) / (R : ℝ) := by positivity
    have hsq : ((L : ℝ) / (R : ℝ)) ^ 2 ≤ (10 * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hdiv_nn hdiv 2
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hNcast : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
    rw [hNcast]
    nlinarith
  exact ⟨H, P, D, hD_ge1, hBand, ⟨ψ₁, hψ₁⟩, hproj_local, hcomm_terms, hCorr, hlog⟩

end QuantumStorageAreaLaw
