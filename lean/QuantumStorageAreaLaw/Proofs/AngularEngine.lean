-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Defs.Entropy

/-!
# Proofs of Theorem 3.3 variable-padding engine and Corollary 3.4 core

Unconditional proof of the variable-padding width bounds, 1/2-Lipschitz regularity,
dyadic scaling, two-side clearance, and conditional dyadic induction closure (Theorem 3.3),
plus symmetric-difference entropy subadditivity and dual-vertex parity (Corollary 3.4).
-/

@[expose] public section

namespace QuantumStorageAreaLaw

private lemma exp_cubic_lower (x : ℝ) (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h1 : 0 ≤ x ^ 2 / 2 := by positivity
  linarith

private lemma geom_range_sum (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma geom_tail_sum (N : ℕ) :
    ∀ k ≤ N, ∑ j ∈ Finset.Ico k N, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  intro k hk
  have hsub : Finset.Ico k N ⊆ Finset.range N := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have h1 : ∑ j ∈ Finset.Ico k N, ((1 / 2 : ℝ) ^ j) ≤
      ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 := geom_range_sum N
  have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

theorem thm_3_3_variable_padding_proof :
    (∀ s d l : ℝ, 0 < s → s ≤ l → 0 ≤ d → d ≤ l →
      s ≤ varPadWidth s d ∧ varPadWidth s d ≤ l) ∧
    (∀ s d₁ d₂ : ℝ, 0 < s → 0 ≤ d₁ → 0 ≤ d₂ →
      |varPadWidth s d₁ - varPadWidth s d₂| ≤ (1 / 2 : ℝ) * |d₁ - d₂|) ∧
    (∀ s d : ℝ, 0 < s → 0 ≤ d →
      Real.sqrt 2 * varPadWidth s d ≤ varPadWidth (2 * s) d) ∧
    (∀ s d₁ d₂ dist : ℝ, 0 < s → 0 ≤ d₁ → 0 ≤ d₂ → |d₁ - d₂| ≤ dist →
      varPadWidth s d₁ + varPadWidth s d₂ ≤ 2 * max s d₁ + (1 / 2 : ℝ) * dist) ∧
    (∀ C₅ c₄ : ℝ, 0 ≤ C₅ → 0 < c₄ →
      ∃ s₀ : ℕ, 1 ≤ s₀ ∧
        ∀ (sBase N : ℕ) (J : ℕ → ℝ),
          s₀ ≤ sBase →
          J N = 0 →
          (∀ k < N, J (k + 1) ≤ 1 →
            J k ≤ J (k + 1) +
              C₅ * ((sBase * 2 ^ k : ℝ) ^ 2) * Real.exp (-c₄ * (sBase * 2 ^ k : ℝ))) →
          ∀ k ≤ N, J k ≤ 1) := by
  have h_bounds : ∀ s d l : ℝ, 0 < s → s ≤ l → 0 ≤ d → d ≤ l →
      s ≤ varPadWidth s d ∧ varPadWidth s d ≤ l := by
    intro s d l hs hsl _ hdl
    unfold varPadWidth
    constructor
    · calc s = Real.sqrt (s * s) := (Real.sqrt_mul_self hs.le).symm
        _ ≤ Real.sqrt (s * max s d) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left s d) hs.le)
    · have hl : 0 ≤ l := le_trans hs.le hsl
      calc Real.sqrt (s * max s d) ≤ Real.sqrt (l * l) := by
            apply Real.sqrt_le_sqrt
            have hm : max s d ≤ l := max_le hsl hdl
            exact mul_le_mul hsl hm (le_trans hs.le (le_max_left s d)) hl
        _ = l := Real.sqrt_mul_self hl
  have h_lip : ∀ s d₁ d₂ : ℝ, 0 < s → 0 ≤ d₁ → 0 ≤ d₂ →
      |varPadWidth s d₁ - varPadWidth s d₂| ≤ (1 / 2 : ℝ) * |d₁ - d₂| := by
    intro s d₁ d₂ hs hd₁ hd₂
    unfold varPadWidth
    set a := max s d₁
    set b := max s d₂
    have ha : s ≤ a := le_max_left s d₁
    have hb : s ≤ b := le_max_left s d₂
    have hsa : s ≤ Real.sqrt (s * a) := by
      calc s = Real.sqrt (s * s) := (Real.sqrt_mul_self hs.le).symm
        _ ≤ Real.sqrt (s * a) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha hs.le)
    have hsb : s ≤ Real.sqrt (s * b) := by
      calc s = Real.sqrt (s * s) := (Real.sqrt_mul_self hs.le).symm
        _ ≤ Real.sqrt (s * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hs.le)
    have hden : 2 * s ≤ Real.sqrt (s * a) + Real.sqrt (s * b) := by linarith
    have hden_pos : 0 < Real.sqrt (s * a) + Real.sqrt (s * b) := by linarith
    have hdiff : (Real.sqrt (s * a) - Real.sqrt (s * b)) *
        (Real.sqrt (s * a) + Real.sqrt (s * b)) = s * (a - b) := by
      have h1 : Real.sqrt (s * a) * Real.sqrt (s * a) = s * a :=
        Real.mul_self_sqrt (mul_nonneg hs.le (le_trans hs.le ha))
      have h2 : Real.sqrt (s * b) * Real.sqrt (s * b) = s * b :=
        Real.mul_self_sqrt (mul_nonneg hs.le (le_trans hs.le hb))
      nlinarith
    have hab : |a - b| ≤ |d₁ - d₂| := by
      dsimp only [a, b]
      rw [max_comm s d₁, max_comm s d₂]
      exact abs_max_sub_max_le_abs d₁ d₂ s
    have hprod : |Real.sqrt (s * a) - Real.sqrt (s * b)| *
        (Real.sqrt (s * a) + Real.sqrt (s * b)) = s * |a - b| := by
      rw [← abs_of_pos hden_pos, ← abs_mul, hdiff, abs_mul, abs_of_pos hs]
    have hle : |Real.sqrt (s * a) - Real.sqrt (s * b)| * (2 * s) ≤ s * |d₁ - d₂| := by
      calc |Real.sqrt (s * a) - Real.sqrt (s * b)| * (2 * s)
          ≤ |Real.sqrt (s * a) - Real.sqrt (s * b)| * (Real.sqrt (s * a) + Real.sqrt (s * b)) :=
            mul_le_mul_of_nonneg_left hden (abs_nonneg _)
        _ = s * |a - b| := hprod
        _ ≤ s * |d₁ - d₂| := mul_le_mul_of_nonneg_left hab hs.le
    nlinarith
  have h_scale : ∀ s d : ℝ, 0 < s → 0 ≤ d →
      Real.sqrt 2 * varPadWidth s d ≤ varPadWidth (2 * s) d := by
    intro s d hs _
    unfold varPadWidth
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    have h1 : max s d ≤ max (2 * s) d := max_le_max (by linarith) le_rfl
    have h2 : 0 ≤ 2 * s := by linarith
    calc 2 * (s * max s d) = (2 * s) * max s d := by ring
      _ ≤ (2 * s) * max (2 * s) d := mul_le_mul_of_nonneg_left h1 h2
  have h_clear : ∀ s d₁ d₂ dist : ℝ, 0 < s → 0 ≤ d₁ → 0 ≤ d₂ → |d₁ - d₂| ≤ dist →
      varPadWidth s d₁ + varPadWidth s d₂ ≤ 2 * max s d₁ + (1 / 2 : ℝ) * dist := by
    intro s d₁ d₂ dist hs hd₁ hd₂ hdist
    have hl := h_lip s d₁ d₂ hs hd₁ hd₂
    have h2 : varPadWidth s d₂ - varPadWidth s d₁ ≤ (1 / 2 : ℝ) * |d₁ - d₂| := by
      have := neg_le_abs (varPadWidth s d₁ - varPadWidth s d₂)
      linarith
    have h1 : varPadWidth s d₁ ≤ max s d₁ := by
      unfold varPadWidth
      have hm : 0 ≤ max s d₁ := le_trans hs.le (le_max_left s d₁)
      calc Real.sqrt (s * max s d₁) ≤ Real.sqrt (max s d₁ * max s d₁) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left s d₁) hm)
        _ = max s d₁ := Real.sqrt_mul_self hm
    linarith
  refine ⟨h_bounds, h_lip, h_scale, h_clear, ?_⟩
  intro C₅ c₄ hC₅ hc₄
  obtain ⟨M, hM⟩ := exists_nat_gt (12 * C₅ / c₄ ^ 3)
  refine ⟨max 1 M, le_max_left 1 M, ?_⟩
  intro sBase N J hsBase hJN hstep
  have hsBase_pos : (0 : ℝ) < (sBase : ℝ) := by
    have : 1 ≤ sBase := le_trans (le_max_left 1 M) hsBase
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hM_le : (12 * C₅ / c₄ ^ 3) ≤ (sBase : ℝ) := by
    have : (M : ℝ) ≤ (sBase : ℝ) := by exact_mod_cast le_trans (le_max_right 1 M) hsBase
    linarith
  have hterm_le : ∀ k : ℕ,
      C₅ * ((sBase * 2 ^ k : ℝ) ^ 2) * Real.exp (-c₄ * (sBase * 2 ^ k : ℝ)) ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    intro k
    set y : ℝ := (sBase : ℝ) * (2 : ℝ) ^ k
    have hy_pos : 0 < y := by positivity
    have hcy_nn : 0 ≤ c₄ * y := by positivity
    have hexp : (c₄ * y) ^ 3 / 6 ≤ Real.exp (c₄ * y) := exp_cubic_lower (c₄ * y) hcy_nn
    have hexp_pos : 0 < Real.exp (c₄ * y) := Real.exp_pos _
    have hcy3_pos : 0 < (c₄ * y) ^ 3 := by positivity
    have hneg : Real.exp (-c₄ * y) ≤ 6 / (c₄ * y) ^ 3 := by
      have : -c₄ * y = -(c₄ * y) := by ring
      rw [this, Real.exp_neg, inv_eq_one_div]
      rw [div_le_div_iff₀ hexp_pos hcy3_pos]
      linarith
    have hstep1 : C₅ * y ^ 2 * Real.exp (-c₄ * y) ≤ C₅ * y ^ 2 * (6 / (c₄ * y) ^ 3) :=
      mul_le_mul_of_nonneg_left hneg (by positivity)
    have hsimp : C₅ * y ^ 2 * (6 / (c₄ * y) ^ 3) = (6 * C₅ / c₄ ^ 3) / y := by
      have hc3 : c₄ ^ 3 ≠ 0 := by positivity
      have hy0 : y ≠ 0 := ne_of_gt hy_pos
      field_simp
    have hbase : 6 * C₅ / c₄ ^ 3 ≤ (1 / 2 : ℝ) * (sBase : ℝ) := by
      have hhalf : 6 * C₅ / c₄ ^ 3 = (1 / 2 : ℝ) * (12 * C₅ / c₄ ^ 3) := by ring
      linarith
    have hstep2 : (6 * C₅ / c₄ ^ 3) / y ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
      rw [div_le_iff₀ hy_pos]
      have hpow : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) = 1 := by
        rw [← mul_pow]; norm_num
      have hmul : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) * y = (1 / 2 : ℝ) * (sBase : ℝ) := by
        dsimp [y]
        calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ((sBase : ℝ) * (2 : ℝ) ^ k)
            = (1 / 2 : ℝ) * (sBase : ℝ) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
          _ = (1 / 2 : ℝ) * (sBase : ℝ) := by rw [hpow, mul_one]
      linarith
    linarith
  -- Backward induction on d = N - k
  have hind : ∀ d ≤ N,
      J (N - d) ≤ ∑ j ∈ Finset.Ico (N - d) N, ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp [hJN]
    | succ d ih =>
      intro hd
      have hdN : d ≤ N := Nat.le_of_succ_le hd
      have hprev := ih hdN
      have hprev_le1 : J (N - d) ≤ 1 := by
        have hsum : ∑ j ∈ Finset.Ico (N - d) N, ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j)) ≤ 1 := by
          rw [← Finset.mul_sum]
          have := geom_tail_sum N (N - d) (Nat.sub_le N d)
          linarith
        linarith
      have hlt : N - (d + 1) < N := by omega
      have hsucc : N - (d + 1) + 1 = N - d := by omega
      have hcur := hstep (N - (d + 1)) hlt (by rwa [hsucc])
      rw [hsucc] at hcur
      have hico : Finset.Ico (N - (d + 1)) N =
          insert (N - (d + 1)) (Finset.Ico (N - d) N) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      have ht := hterm_le (N - (d + 1))
      linarith
  intro k hk
  have hd : N - k ≤ N := Nat.sub_le N k
  have h1 := hind (N - k) hd
  have hsub : N - (N - k) = k := Nat.sub_sub_self hk
  rw [hsub] at h1
  have hsum : ∑ j ∈ Finset.Ico k N, ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j)) ≤ 1 := by
    rw [← Finset.mul_sum]
    have := geom_tail_sum N k hk
    linarith
  linarith

theorem cor_3_4_symm_diff_and_contour_proof (q : ℕ) (ent : QuantumEntropyLaws q) :
    (∀ {L D : ℕ} (ψ : Config (Site L) q × Fin D → ℂ) (U V : Finset (Site L)),
      vecNormSq ψ = 1 →
      ent.S ψ (symmDiff U V, false) ≤ ent.S ψ (U, false) + ent.S ψ (V, false)) ∧
    (∀ (L : ℕ) (A : Finset (Site L)) (i j : Fin (L + 1)),
      Even (dualVertexDeg L A i j)) := by
  constructor
  · intro L D ψ U V hψ
    let A : Finset (Site L) := U \ V
    let B : Finset (Site L) := V \ U
    let I : Finset (Site L) := U ∩ V
    let R : Subsys (Site L) := ((U ∪ V)ᶜ, true)
    have hAB : Disjoint A B := Finset.disjoint_left.mpr (fun x hxA hxB =>
      (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxB).1)
    have hAI : Disjoint A I := Finset.disjoint_left.mpr (fun x hxA hxI =>
      (Finset.mem_sdiff.mp hxA).2 (Finset.mem_inter.mp hxI).2)
    have hAR : subsysDisjoint (A, false) R := by
      refine ⟨Finset.disjoint_left.mpr ?_, by simp⟩
      intro x hxA hxR
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hxA).1
      exact (Finset.mem_compl.mp hxR) (Finset.mem_union_left V hxU)
    have hIR : subsysDisjoint (I, false) R := by
      refine ⟨Finset.disjoint_left.mpr ?_, by simp⟩
      intro x hxI hxR
      have hxU : x ∈ U := (Finset.mem_inter.mp hxI).1
      exact (Finset.mem_compl.mp hxR) (Finset.mem_union_left V hxU)
    have hIA : subsysDisjoint (I, false) (A, false) := ⟨hAI.symm, by simp⟩
    have hRA : subsysDisjoint R (A, false) := ⟨hAR.1.symm, by simp [R]⟩
    -- Step 1: weak monotonicity S(A) + S(B) <= S(U) + S(V) via SSA on (I, R, A) + purity
    have hssa1 := ent.ssa ψ (I, false) R (A, false) hψ hIR hIA hRA
    have h_IA : subsysUnion (I, false) (A, false) = (U, false) := by
      ext x <;> simp [subsysUnion, I, A]
      tauto
    have h_RA_compl : subsysCompl (subsysUnion R (A, false)) = (V, false) := by
      ext x
      · simp only [subsysCompl, subsysUnion, R, A, Finset.mem_compl, Finset.mem_union,
          Finset.mem_sdiff]
        tauto
      · simp [subsysCompl, subsysUnion, R]
    have h_IRA_compl : subsysCompl (subsysUnion (subsysUnion (I, false) R) (A, false)) = (B, false) := by
      ext x
      · simp only [subsysCompl, subsysUnion, R, I, A, B, Finset.mem_compl, Finset.mem_union,
          Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · simp [subsysCompl, subsysUnion, R]
    have hS_RA : ent.S ψ (subsysUnion R (A, false)) = ent.S ψ (V, false) := by
      rw [ent.purity ψ _ hψ, h_RA_compl]
    have hS_IRA : ent.S ψ (subsysUnion (subsysUnion (I, false) R) (A, false)) = ent.S ψ (B, false) := by
      rw [ent.purity ψ _ hψ, h_IRA_compl]
    rw [h_IA, hS_RA, hS_IRA] at hssa1
    -- Step 2: subadditivity S(A ∪ B) <= S(A) + S(B) via SSA with Z = (∅, false)
    have hssa2 := ent.ssa ψ (A, false) (B, false) (∅, false) hψ
      ⟨hAB, by simp⟩ ⟨Finset.disjoint_empty_right A, by simp⟩ ⟨Finset.disjoint_empty_right B, by simp⟩
    have h_A0 : subsysUnion (A, false) (∅, false) = (A, false) := by simp [subsysUnion]
    have h_B0 : subsysUnion (B, false) (∅, false) = (B, false) := by simp [subsysUnion]
    have h_AB0 : subsysUnion (subsysUnion (A, false) (B, false)) (∅, false) = (symmDiff U V, false) := by
      ext x
      · simp [subsysUnion, A, B, symmDiff]
      · simp [subsysUnion]
    rw [ent.empty ψ hψ, h_A0, h_B0, h_AB0] at hssa2
    linarith
  · intro L A i j
    unfold dualVertexDeg
    cases openGridMem L A (i.val : ℤ) (j.val : ℤ) <;>
    cases openGridMem L A ((i.val : ℤ) - 1) (j.val : ℤ) <;>
    cases openGridMem L A (i.val : ℤ) ((j.val : ℤ) - 1) <;>
    cases openGridMem L A ((i.val : ℤ) - 1) ((j.val : ℤ) - 1) <;>
    decide

end QuantumStorageAreaLaw
