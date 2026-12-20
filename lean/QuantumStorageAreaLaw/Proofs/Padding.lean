-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Proofs.MatrixCore

/-!
# Proof of Lemma 4.3 (Padding open boundaries)

Unconditional finite-dimensional construction of the padded Hamiltonian
$\widehat{H} = H + \sum_{x \in \widehat{\Lambda} \setminus \Lambda} (w + \Delta)(I - |0\rangle\langle 0|_x)$
and explicit product projection $\widehat{P} = P \otimes |0\cdots 0\rangle\langle 0\cdots 0|$,
preserving the isolated gapped band, exact erasure-correctability, and exterior decoder
entanglement fidelity.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

private def padSite {L Lhat : ℕ} (hL : L ≤ Lhat) (x : Site L) : Site Lhat :=
  (⟨x.1.val, Nat.lt_of_lt_of_le x.1.isLt hL⟩, ⟨x.2.val, Nat.lt_of_lt_of_le x.2.isLt hL⟩)

private lemma padSite_inj {L Lhat : ℕ} (hL : L ≤ Lhat) : Function.Injective (padSite hL) := by
  intro x y h
  have h1 : x.1.val = y.1.val := congr_arg (fun p : Site Lhat => p.1.val) h
  have h2 : x.2.val = y.2.val := congr_arg (fun p : Site Lhat => p.2.val) h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma padSite_distL1 {L Lhat : ℕ} (hL : L ≤ Lhat) (x y : Site L) :
    distL1 .openGrid Lhat (padSite hL x) (padSite hL y) = distL1 .openGrid L x y := rfl

private def inOrigPred (L : ℕ) {Lhat : ℕ} (z : Site Lhat) : Prop :=
  z.1.val < L ∧ z.2.val < L

private instance (L : ℕ) {Lhat : ℕ} (z : Site Lhat) : Decidable (inOrigPred L z) :=
  inferInstanceAs (Decidable (z.1.val < L ∧ z.2.val < L))

private def isZeroOutside {L Lhat q : ℕ} (hq : 1 ≤ q) (x : Config (Site Lhat) q) : Prop :=
  ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = ⟨0, hq⟩

private instance {L Lhat q : ℕ} (hq : 1 ≤ q) (x : Config (Site Lhat) q) :
    Decidable (isZeroOutside (L := L) hq x) :=
  inferInstanceAs (Decidable (∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = ⟨0, hq⟩))

private def restrictCfg {L Lhat q : ℕ} (hL : L ≤ Lhat) (x : Config (Site Lhat) q) :
    Config (Site L) q :=
  fun z => x (padSite hL z)

private def extendCfg {L Lhat q : ℕ} (hq : 1 ≤ q) (x : Config (Site L) q) :
    Config (Site Lhat) q :=
  fun z =>
    if hz : z.1.val < L ∧ z.2.val < L then
      x (⟨z.1.val, hz.1⟩, ⟨z.2.val, hz.2⟩)
    else ⟨0, hq⟩

private lemma restrict_extend {L Lhat q : ℕ} (hq : 1 ≤ q) (hL : L ≤ Lhat) (x : Config (Site L) q) :
    restrictCfg hL (extendCfg hq x) = x := by
  funext z
  simp [restrictCfg, extendCfg, padSite, z.1.isLt, z.2.isLt]

private lemma extend_isZeroOutside {L Lhat q : ℕ} (hq : 1 ≤ q) (x : Config (Site L) q) :
    isZeroOutside (L := L) hq (extendCfg (Lhat := Lhat) hq x) := by
  intro z hz
  unfold extendCfg
  have hnot : ¬(z.1.val < L ∧ z.2.val < L) := by omega
  rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)]

private lemma extend_restrict_of_zero {L Lhat q : ℕ} (hq : 1 ≤ q) (hL : L ≤ Lhat)
    {x : Config (Site Lhat) q} (hx : isZeroOutside (L := L) hq x) :
    extendCfg hq (restrictCfg hL x) = x := by
  funext z
  unfold extendCfg restrictCfg padSite
  by_cases hz : z.1.val < L ∧ z.2.val < L
  · simp [hz]
  · simp [hz]
    exact (hx z (by omega)).symm

private lemma opNormLe_mono {α : Type*} [Fintype α] {A : Matrix α α ℂ} {C₁ C₂ : ℝ}
    (h : OpNormLe A C₁) (hle : C₁ ≤ C₂) : OpNormLe A C₂ := by
  refine ⟨le_trans h.1 hle, fun v => le_trans (h.2 v) ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hle 2) (vecNormSq_nonneg v)

set_option maxHeartbeats 800000 in
theorem lem_4_3_padding_proof
    {L Lhat q ρ D : ℕ} {J E₀ w Δ : ℝ}
    (hq : 1 ≤ q) (hD : 1 ≤ D) (hL : L ≤ Lhat) (hΔ : 0 < Δ) (hw : 0 ≤ w)
    (H : AdmissibleHam .openGrid L q ρ J) (P : SpinOp (Site L) q)
    (V : Matrix (Config (Site L) q) (Fin D) ℂ)
    (hBand : HasGappedBand H.toMatrix P E₀ w Δ D)
    (hIso : RangeIsometry V P) :
    ∃ (Hhat : AdmissibleHam .openGrid Lhat q ρ (max J (w + Δ)))
      (Phat : SpinOp (Site Lhat) q)
      (Vhat : Matrix (Config (Site Lhat) q) (Fin D) ℂ),
      (∀ x y : Config (Site Lhat) q,
        Phat x y =
          if (∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = ⟨0, hq⟩ ∧ y z = ⟨0, hq⟩) then
            P (fun z : Site L => x (⟨z.1.val, Nat.lt_of_lt_of_le z.1.isLt hL⟩,
                                    ⟨z.2.val, Nat.lt_of_lt_of_le z.2.isLt hL⟩))
              (fun z : Site L => y (⟨z.1.val, Nat.lt_of_lt_of_le z.1.isLt hL⟩,
                                    ⟨z.2.val, Nat.lt_of_lt_of_le z.2.isLt hL⟩))
          else 0) ∧
      HasGappedBand Hhat.toMatrix Phat E₀ w Δ D ∧
      RangeIsometry Vhat Phat ∧
      (∀ Qhat : Finset (Site Lhat),
        let Q := Finset.univ.filter (fun x : Site L =>
          (⟨x.1.val, Nat.lt_of_lt_of_le x.1.isLt hL⟩,
           ⟨x.2.val, Nat.lt_of_lt_of_le x.2.isLt hL⟩) ∈ Qhat)
        IsCorrectable P Q → IsCorrectable Phat Qhat) ∧
      (∀ (Qhat : Finset (Site Lhat)),
        let Q := Finset.univ.filter (fun x : Site L =>
          (⟨x.1.val, Nat.lt_of_lt_of_le x.1.isLt hL⟩,
           ⟨x.2.val, Nat.lt_of_lt_of_le x.2.isLt hL⟩) ∈ Qhat)
        ∀ dec : CPTPMap (Config {z : Site L // z ∉ Q} q) (Fin D),
        ∃ dechat : CPTPMap (Config {z : Site Lhat // z ∉ Qhat} q) (Fin D),
          entFidelity Vhat Qhat dechat = entFidelity V Q dec) := by
  let zeroFin : Fin q := ⟨0, hq⟩
  let outsideSites : Finset (Site Lhat) :=
    Finset.univ.filter (fun z : Site Lhat => L ≤ z.1.val ∨ L ≤ z.2.val)
  let embTerms : Finset (Finset (Site Lhat)) := H.terms.image (fun X => X.image (padSite hL))
  let padTerms : Finset (Finset (Site Lhat)) := outsideSites.image (fun z => {z})
  -- Disjointness of embTerms and padTerms: every site in an embTerm has z.1 < L ∧ z.2 < L
  have hdisj_terms : Disjoint embTerms padTerms := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨X, hX, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨z, hz, heq⟩
    have hz_in : z ∈ X.image (padSite hL) := by rw [← heq]; exact Finset.mem_singleton_self z
    rcases Finset.mem_image.mp hz_in with ⟨x, _, hxz⟩
    have hz_out := (Finset.mem_filter.mp hz).2
    have h1 : z.1.val = x.1.val := congr_arg (fun p : Site Lhat => p.1.val) hxz.symm
    have h2 : z.2.val = x.2.val := congr_arg (fun p : Site Lhat => p.2.val) hxz.symm
    have hx1 := x.1.isLt; have hx2 := x.2.isLt
    omega
  -- Pullback of any subset S ⊆ Site Lhat to Site L
  let pullSet : Finset (Site Lhat) → Finset (Site L) := fun S =>
    Finset.univ.filter (fun x : Site L => padSite hL x ∈ S)
  have hpull_image : ∀ X : Finset (Site L), pullSet (X.image (padSite hL)) = X := by
    intro X; ext x
    simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hxy⟩ => by rwa [← padSite_inj hL hxy], fun hx => ⟨x, hx, rfl⟩⟩
  -- Local operator on S : Finset (Site Lhat)
  -- If S ∈ embTerms: transport H.termOp (pullSet S); else if S = {z}: (w+Δ) (1 - |0⟩⟨0|)
  let localTermOp : (S : Finset (Site Lhat)) → SpinOp S q := fun S =>
    if hS : S ∈ embTerms then
      Matrix.of (fun c₁ c₂ =>
        H.termOp (pullSet S)
          (fun x => c₁ ⟨padSite hL x.1, (Finset.mem_filter.mp x.2).2⟩)
          (fun x => c₂ ⟨padSite hL x.1, (Finset.mem_filter.mp x.2).2⟩))
    else
      Matrix.of (fun c₁ c₂ =>
        if c₁ = c₂ then
          if ∀ z : S, c₁ z = zeroFin then 0 else ((w + Δ : ℝ) : ℂ)
        else 0)
  -- Check AdmissibleHam properties
  have hTerm_herm : ∀ S ∈ embTerms ∪ padTerms, (localTermOp S).IsHermitian := by
    intro S hS
    dsimp only [localTermOp]
    split_ifs with h1
    · rcases Finset.mem_image.mp h1 with ⟨X, hX, rfl⟩
      have hXeq : pullSet (X.image (padSite hL)) = X := hpull_image X
      ext c₁ c₂
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      have hh := congr_fun (congr_fun (H.hermitian (pullSet (X.image (padSite hL))) (by rwa [hXeq])).eq
        (fun x => c₁ ⟨padSite hL x.1, (Finset.mem_filter.mp x.2).2⟩))
        (fun x => c₂ ⟨padSite hL x.1, (Finset.mem_filter.mp x.2).2⟩)
      simpa [Matrix.conjTranspose_apply] using hh
    · ext c₁ c₂
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : c₁ = c₂
      · subst h; simp only [↓reduceIte]; split_ifs <;> simp
      · have h' : c₂ ≠ c₁ := fun hc => h hc.symm
        simp [h, h']
  have hTerm_norm : ∀ S ∈ embTerms ∪ padTerms, OpNormLe (localTermOp S) (max J (w + Δ)) := by
    intro S hS
    dsimp only [localTermOp]
    split_ifs with h1
    · rcases Finset.mem_image.mp h1 with ⟨X, hX, rfl⟩
      have hXeq : pullSet (X.image (padSite hL)) = X := hpull_image X
      have hHnorm := H.norm_le (pullSet (X.image (padSite hL))) (by rwa [hXeq])
      -- Bijection between Config (X.image (padSite hL)) q and Config (pullSet (X.image (padSite hL))) q
      let eC : Config (X.image (padSite hL)) q ≃ Config (pullSet (X.image (padSite hL))) q := {
        toFun := fun c x => c ⟨padSite hL x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun c z =>
          c ⟨(⟨z.1.1.val, by
                rcases Finset.mem_image.mp z.2 with ⟨x, _, hxz⟩
                have : z.1.1.val = x.1.val := congr_arg (fun p : Site Lhat => p.1.val) hxz.symm
                omega⟩,
              ⟨z.1.2.val, by
                rcases Finset.mem_image.mp z.2 with ⟨x, _, hxz⟩
                have : z.1.2.val = x.2.val := congr_arg (fun p : Site Lhat => p.2.val) hxz.symm
                omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
        left_inv := fun c => by funext z; congr 1
        right_inv := fun c => by funext x; congr 1
      }
      apply opNormLe_mono _ (le_max_left J (w + Δ))
      refine ⟨hHnorm.1, fun v => ?_⟩
      have hv_eq : vecNormSq v = vecNormSq (v ∘ eC.symm) := by
        unfold vecNormSq; exact (Equiv.sum_comp eC.symm _).symm
      have hAv_eq : vecNormSq ((Matrix.of (fun c₁ c₂ => H.termOp (pullSet (X.image (padSite hL))) (eC c₁) (eC c₂))).mulVec v) =
          vecNormSq ((H.termOp (pullSet (X.image (padSite hL)))).mulVec (v ∘ eC.symm)) := by
        unfold vecNormSq
        rw [← Equiv.sum_comp eC.symm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        congr 2
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
        rw [← Equiv.sum_comp eC.symm]
        refine Finset.sum_congr rfl (fun c' _ => by simp)
      change vecNormSq ((Matrix.of (fun c₁ c₂ => H.termOp (pullSet (X.image (padSite hL))) (eC c₁) (eC c₂))).mulVec v) ≤ _
      rw [hv_eq, hAv_eq]
      exact hHnorm.2 (v ∘ eC.symm)
    · apply opNormLe_mono _ (le_max_right J (w + Δ))
      refine ⟨by linarith, fun v => ?_⟩
      unfold vecNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun c _ => ?_)
      have hmul : (Matrix.of (fun c₁ c₂ : Config S q =>
          if c₁ = c₂ then if ∀ z : S, c₁ z = zeroFin then 0 else ((w + Δ : ℝ) : ℂ) else 0)).mulVec v c =
          (if ∀ z : S, c z = zeroFin then 0 else ((w + Δ : ℝ) : ℂ)) * v c := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc'.symm]
        · intro h; exact absurd (Finset.mem_univ c) h
      rw [hmul, norm_mul, mul_pow]
      split_ifs
      · simp; positivity
      · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ w + Δ)]
  let Hhat : AdmissibleHam .openGrid Lhat q ρ (max J (w + Δ)) := {
    terms := embTerms ∪ padTerms
    termOp := localTermOp
    nonempty := fun S hS => by
      rcases Finset.mem_union.mp hS with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨X, hX, rfl⟩
        exact (H.nonempty X hX).image _
      · rcases Finset.mem_image.mp h2 with ⟨z, _, rfl⟩
        exact Finset.singleton_nonempty z
    diam_le := fun S hS => by
      rcases Finset.mem_union.mp hS with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨X, hX, rfl⟩
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        rw [padSite_distL1]
        exact H.diam_le X hX x hx y hy
      · rcases Finset.mem_image.mp h2 with ⟨z, _, rfl⟩
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        simp [distL1, coordDist]
    hermitian := hTerm_herm
    norm_le := hTerm_norm
  }
  -- Define Phat and Vhat
  let Phat : SpinOp (Site Lhat) q := Matrix.of (fun x y =>
    if (∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) then
      P (restrictCfg hL x) (restrictCfg hL y)
    else 0)
  let Vhat : Matrix (Config (Site Lhat) q) (Fin D) ℂ := Matrix.of (fun x a =>
    if isZeroOutside (L := L) hq x then V (restrictCfg hL x) a else 0)
  -- Helper: sum over Config (Site Lhat) q restricted to isZeroOutside equals sum over Config (Site L) q
  have hsum_zero : ∀ f : Config (Site Lhat) q → ℂ,
      (∀ x, ¬ isZeroOutside (L := L) hq x → f x = 0) →
      ∑ x : Config (Site Lhat) q, f x = ∑ x : Config (Site L) q, f (extendCfg hq x) := by
    intro f hf
    have hsub : ∑ x : Config (Site Lhat) q, f x =
        ∑ x ∈ Finset.univ.filter (fun x => isZeroOutside (L := L) hq x), f x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : isZeroOutside (L := L) hq x
      · simp [hx]
      · simp [hx, hf x hx]
    rw [hsub]
    refine (Finset.sum_bij (fun x _ => extendCfg hq x) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, extend_isZeroOutside hq x⟩
    · intro x₁ _ x₂ _ heq
      have := congr_arg (restrictCfg hL) heq
      rwa [restrict_extend hq hL, restrict_extend hq hL] at this
    · intro y hy
      exact ⟨restrictCfg hL y, Finset.mem_univ _, extend_restrict_of_zero hq hL (Finset.mem_filter.mp hy).2⟩
  -- RangeIsometry Vhat Phat
  have hIso_hat : RangeIsometry Vhat Phat := by
    constructor
    · ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vhat, Matrix.of_apply]
      rw [hsum_zero _ (fun x hx => by simp [hx])]
      have h1 : ∀ x : Config (Site L) q,
          star (if isZeroOutside (L := L) hq (extendCfg (Lhat := Lhat) hq x) then V (restrictCfg hL (extendCfg hq x)) a else 0) *
          (if isZeroOutside (L := L) hq (extendCfg (Lhat := Lhat) hq x) then V (restrictCfg hL (extendCfg hq x)) b else 0) =
          star (V x a) * V x b := by
        intro x
        simp only [extend_isZeroOutside, ↓reduceIte, restrict_extend]
      simp_rw [h1]
      have := congr_fun (congr_fun hIso.iso a) b
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    · ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vhat, Phat, Matrix.of_apply]
      have hiff : (isZeroOutside (L := L) hq x ∧ isZeroOutside (L := L) hq y) ↔
          (∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) :=
        ⟨fun ⟨hx, hy⟩ z hz => ⟨hx z hz, hy z hz⟩,
         fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩⟩
      by_cases hxy : isZeroOutside (L := L) hq x ∧ isZeroOutside (L := L) hq y
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hxy) h)]
        have hx := hxy.1; have hy := hxy.2
        simp_rw [ite_eq_left_iff.mpr (fun h => absurd hx h), ite_eq_left_iff.mpr (fun h => absurd hy h)]
        have := congr_fun (congr_fun hIso.range_eq (restrictCfg hL x)) (restrictCfg hL y)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hxy)]
        refine Finset.sum_eq_zero (fun a _ => ?_)
        by_cases hx : isZeroOutside (L := L) hq x
        · have hy : ¬ isZeroOutside (L := L) hq y := fun h => hxy ⟨hx, h⟩
          simp [hy]
        · simp [hx]
  -- Evaluate Hhat.toMatrix = H_emb + H_pad
  let H_emb : SpinOp (Site Lhat) q := Matrix.of (fun x y =>
    if (∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = y z) then
      H.toMatrix (restrictCfg hL x) (restrictCfg hL y)
    else 0)
  let penaltyCount : Config (Site Lhat) q → ℕ := fun x =>
    (outsideSites.filter (fun z => x z ≠ zeroFin)).card
  let H_pad : SpinOp (Site Lhat) q := Matrix.of (fun x y =>
    if x = y then ((penaltyCount x : ℝ) * (w + Δ) : ℝ) else 0)
  have hHhat_eq : Hhat.toMatrix = H_emb + H_pad := by
    unfold AdmissibleHam.toMatrix
    dsimp only [Hhat]
    rw [Finset.sum_union hdisj_terms]
    congr 1
    · -- Sum over embTerms equals H_emb
      rw [Finset.sum_image (fun X₁ _ X₂ _ heq => by
        have := congr_arg pullSet heq
        rwa [hpull_image, hpull_image] at this)]
      ext x y
      simp only [Matrix.sum_apply, H_emb, Matrix.of_apply, AdmissibleHam.toMatrix]
      by_cases hout : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = y z
      · rw [ite_eq_left_iff.mpr (fun h => absurd hout h)]
        refine Finset.sum_congr rfl (fun X hX => ?_)
        dsimp only [embedOp, Matrix.of_apply, localTermOp]
        have hmem : X.image (padSite hL) ∈ embTerms := Finset.mem_image.mpr ⟨X, hX, rfl⟩
        have hcond_iff : (∀ z : Site Lhat, z ∉ X.image (padSite hL) → x z = y z) ↔
            (∀ z : Site L, z ∉ X → restrictCfg hL x z = restrictCfg hL y z) := by
          constructor
          · intro h z hz
            apply h (padSite hL z)
            intro hmem'; rcases Finset.mem_image.mp hmem' with ⟨z', hz', hzz'⟩
            exact hz (padSite_inj hL hzz' ▸ hz')
          · intro h z hz
            by_cases hz_in : z.1.val < L ∧ z.2.val < L
            · let z' : Site L := (⟨z.1.val, hz_in.1⟩, ⟨z.2.val, hz_in.2⟩)
              have hz_eq : padSite hL z' = z := by ext <;> rfl
              have hz'_not : z' ∉ X := fun hx => hz (hz_eq ▸ Finset.mem_image.mpr ⟨z', hx, rfl⟩)
              simpa [restrictCfg, hz_eq] using h z' hz'_not
            · exact hout z (by omega)
        by_cases hcond : ∀ z : Site L, z ∉ X → restrictCfg hL x z = restrictCfg hL y z
        · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond_iff.mpr hcond) h),
              ite_eq_left_iff.mpr (fun h => absurd hcond h),
              dite_eq_left_iff.mpr (fun h => absurd hmem h)]
          dsimp only [Matrix.of_apply]
          have htransport : ∀ (Y : Finset (Site L)) (hY : Y = X)
              (c₁ c₂ : Config Y q) (d₁ d₂ : Config X q),
              (∀ z (hz : z ∈ X), c₁ ⟨z, hY ▸ hz⟩ = d₁ ⟨z, hz⟩) →
              (∀ z (hz : z ∈ X), c₂ ⟨z, hY ▸ hz⟩ = d₂ ⟨z, hz⟩) →
              H.termOp Y c₁ c₂ = H.termOp X d₁ d₂ := by
            rintro Y rfl c₁ c₂ d₁ d₂ h1 h2
            have hc1 : c₁ = d₁ := funext (fun z => h1 z.1 z.2)
            have hc2 : c₂ = d₂ := funext (fun z => h2 z.1 z.2)
            rw [hc1, hc2]
          exact htransport _ (hpull_image X) _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond_iff.mp h) hcond),
              ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hout)]
        refine Finset.sum_eq_zero (fun X hX => ?_)
        dsimp only [embedOp, Matrix.of_apply]
        have hnot : ¬(∀ z : Site Lhat, z ∉ X.image (padSite hL) → x z = y z) := by
          intro h; apply hout; intro z hz
          apply h z
          intro hmem'; rcases Finset.mem_image.mp hmem' with ⟨x', _, hxz⟩
          have h1 : z.1.val = x'.1.val := congr_arg (fun p : Site Lhat => p.1.val) hxz.symm
          have h2 : z.2.val = x'.2.val := congr_arg (fun p : Site Lhat => p.2.val) hxz.symm
          have hx1 := x'.1.isLt; have hx2 := x'.2.isLt; omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    · -- Sum over padTerms equals H_pad
      rw [Finset.sum_image (fun z₁ _ z₂ _ heq => Finset.singleton_injective heq)]
      ext x y
      simp only [Matrix.sum_apply, H_pad, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have hterm : ∀ z ∈ outsideSites,
            embedOp ({z} : Finset (Site Lhat)) (localTermOp {z}) x x =
            if x z ≠ zeroFin then ((w + Δ : ℝ) : ℂ) else 0 := by
          intro z hz
          have hnot_emb : ({z} : Finset (Site Lhat)) ∉ embTerms :=
            Finset.disjoint_right.mp hdisj_terms (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
          dsimp only [embedOp, Matrix.of_apply, localTermOp]
          rw [dite_eq_right_iff.mpr (fun h => absurd h hnot_emb)]
          have htriv : ∀ w, w ∉ ({z} : Finset (Site Lhat)) → x w = x w := fun _ _ => rfl
          rw [ite_eq_left_iff.mpr (fun h => absurd htriv h)]
          dsimp only [Matrix.of_apply]
          simp only [↓reduceIte]
          by_cases hxz : x z = zeroFin
          · have hall : ∀ w : ({z} : Finset (Site Lhat)), x w.1 = zeroFin := fun w => by
              rw [Finset.mem_singleton.mp w.2]; exact hxz
            simp [hxz, hall]
          · have hnotall : ¬(∀ w : ({z} : Finset (Site Lhat)), x w.1 = zeroFin) := fun h =>
              hxz (h ⟨z, Finset.mem_singleton_self z⟩)
            simp [hxz]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
        push_cast; ring
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero (fun z hz => ?_)
        have hnot_emb : ({z} : Finset (Site Lhat)) ∉ embTerms :=
          Finset.disjoint_right.mp hdisj_terms (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
        dsimp only [embedOp, Matrix.of_apply, localTermOp]
        rw [dite_eq_right_iff.mpr (fun h => absurd h hnot_emb)]
        by_cases hcond : ∀ w, w ∉ ({z} : Finset (Site Lhat)) → x w = y w
        · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
          dsimp only [Matrix.of_apply]
          have hne_z : (fun w : ({z} : Finset (Site Lhat)) => x w.1) ≠ (fun w => y w.1) := by
            intro heq; apply hxy; funext w
            by_cases hwz : w = z
            · subst hwz; exact congr_fun heq ⟨w, Finset.mem_singleton_self w⟩
            · exact hcond w (by simp [hwz])
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne_z)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
  -- Helper: H_emb.IsHermitian and H_emb ≥ E₀ • 1
  have hHhat_herm : Hhat.toMatrix.IsHermitian := by
    unfold AdmissibleHam.toMatrix
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    ext x y
    simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : (∀ z, z ∉ S → y z = x z) ↔ (∀ z, z ∉ S → x z = y z) :=
      ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
    by_cases hxy : ∀ z, z ∉ S → x z = y z
    · have hyx := hiff.mpr hxy
      rw [ite_eq_left_iff.mpr (fun h => absurd hxy h), ite_eq_left_iff.mpr (fun h => absurd hyx h)]
      exact congr_fun (congr_fun (Hhat.hermitian S hS).eq _) _
    · have hyx : ¬(∀ z, z ∉ S → y z = x z) := fun h => hxy (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxy), ite_eq_right_iff.mpr (fun h => absurd h hyx), star_zero]
  have hPhat_proj : IsOrthProj Phat := by
    rw [← hIso_hat.range_eq]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vhatᴴ Vhat Vhatᴴ, hIso_hat.iso, Matrix.one_mul]
  -- H_pad * Phat = 0 and Phat * H_pad = 0
  have hHpad_Phat : H_pad * Phat = 0 := by
    ext x y
    simp only [Matrix.mul_apply, H_pad, Phat, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin
      · have hcnt0 : penaltyCount x = 0 := by
          dsimp only [penaltyCount]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz
          simp only [outsideSites, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          simp [(hxy z hz).1]
        simp [hcnt0]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hxy), mul_zero]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hPhat_Hpad : Phat * H_pad = 0 := by
    have hHpad_herm : H_pad.IsHermitian := by
      ext x y; simp only [H_pad, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : x = y
      · subst h; simp
      · have h' : y ≠ x := fun hc => h hc.symm; simp [h, h']
    have h := congr_arg Matrix.conjTranspose hHpad_Phat
    rwa [Matrix.conjTranspose_mul, hPhat_proj.1.eq, hHpad_herm.eq, Matrix.conjTranspose_zero] at h
  -- H_emb * Phat = Phat * H_emb
  have hHemb_Phat : H_emb * Phat = Phat * H_emb := by
    ext x y
    simp only [Matrix.mul_apply, H_emb, Phat, Matrix.of_apply]
    have hiff : (isZeroOutside (L := L) hq x ∧ isZeroOutside (L := L) hq y) ↔
        (∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) :=
      ⟨fun ⟨hx, hy⟩ z hz => ⟨hx z hz, hy z hz⟩,
       fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩⟩
    by_cases hxy : isZeroOutside (L := L) hq x ∧ isZeroOutside (L := L) hq y
    · rw [hsum_zero _ (fun u hu => by
          have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → u z = zeroFin ∧ y z = zeroFin) :=
            fun h => hu (fun z hz => (h z hz).1)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]),
          hsum_zero _ (fun u hu => by
          have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ u z = zeroFin) :=
            fun h => hu (fun z hz => (h z hz).2)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul])]
      have hL_term : ∀ u : Config (Site L) q,
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = extendCfg hq u z then
            H.toMatrix (restrictCfg hL x) (restrictCfg hL (extendCfg hq u)) else 0) *
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → extendCfg hq u z = zeroFin ∧ y z = zeroFin then
            P (restrictCfg hL (extendCfg hq u)) (restrictCfg hL y) else 0) =
          H.toMatrix (restrictCfg hL x) u * P u (restrictCfg hL y) := by
        intro u
        have h1 : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = extendCfg hq u z :=
          fun z hz => (hxy.1 z hz).trans (extend_isZeroOutside hq u z hz).symm
        have h2 : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → extendCfg hq u z = zeroFin ∧ y z = zeroFin :=
          fun z hz => ⟨extend_isZeroOutside hq u z hz, hxy.2 z hz⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
            ite_eq_left_iff.mpr (fun h => absurd h2 h), restrict_extend hq hL]
      have hR_term : ∀ u : Config (Site L) q,
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ extendCfg hq u z = zeroFin then
            P (restrictCfg hL x) (restrictCfg hL (extendCfg hq u)) else 0) *
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → extendCfg hq u z = y z then
            H.toMatrix (restrictCfg hL (extendCfg hq u)) (restrictCfg hL y) else 0) =
          P (restrictCfg hL x) u * H.toMatrix u (restrictCfg hL y) := by
        intro u
        have h1 : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ extendCfg hq u z = zeroFin :=
          fun z hz => ⟨hxy.1 z hz, extend_isZeroOutside hq u z hz⟩
        have h2 : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → extendCfg hq u z = y z :=
          fun z hz => (extend_isZeroOutside hq u z hz).trans (hxy.2 z hz).symm
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
            ite_eq_left_iff.mpr (fun h => absurd h2 h), restrict_extend hq hL]
      simp_rw [hL_term, hR_term]
      exact congr_fun (congr_fun hBand.comm (restrictCfg hL x)) (restrictCfg hL y)
    · -- Both sides are 0!
      have hL0 : ∑ u : Config (Site Lhat) q,
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = u z then
            H.toMatrix (restrictCfg hL x) (restrictCfg hL u) else 0) *
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → u z = zeroFin ∧ y z = zeroFin then
            P (restrictCfg hL u) (restrictCfg hL y) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun u _ => ?_)
        by_cases h1 : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = u z
        · have h2 : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → u z = zeroFin ∧ y z = zeroFin) := by
            intro h; apply hxy
            exact ⟨fun z hz => (h1 z hz).trans (h z hz).1, fun z hz => (h z hz).2⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
      have hR0 : ∑ u : Config (Site Lhat) q,
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ u z = zeroFin then
            P (restrictCfg hL x) (restrictCfg hL u) else 0) *
          (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → u z = y z then
            H.toMatrix (restrictCfg hL u) (restrictCfg hL y) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun u _ => ?_)
        by_cases h1 : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ u z = zeroFin
        · have h2 : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → u z = y z) := by
            intro h; apply hxy
            exact ⟨fun z hz => (h1 z hz).1, fun z hz => (h z hz).symm.trans (h1 z hz).2⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
      rw [hL0, hR0]
  -- Now prove HasGappedBand Hhat.toMatrix Phat E₀ w Δ D
  have hBand_hat : HasGappedBand Hhat.toMatrix Phat E₀ w Δ D := by
    refine ⟨hD, hHhat_herm, hPhat_proj, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hHhat_eq, add_mul, mul_add, hHemb_Phat, hHpad_Phat, hPhat_Hpad]
    · rw [← hIso_hat.range_eq, Matrix.trace_mul_comm, hIso_hat.iso, Matrix.trace_one, Fintype.card_fin]
    · -- band_lo: E₀ • Phat ≤ Phat * Hhat * Phat
      have hL_h : ((E₀ : ℂ) • Phat).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPhat_proj.1.eq]
      have hR_h : (Phat * Hhat.toMatrix * Phat).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hPhat_proj.1.eq, hHhat_herm.eq, Matrix.mul_assoc]
      rw [matrixLe_iff_quad hL_h hR_h]
      intro v
      -- Restrict v to the zero-outside subspace: v₀ : Config (Site L) q → ℂ := fun x => v (extendCfg hq x)
      let v₀ : Config (Site L) q → ℂ := fun x => v (extendCfg hq x)
      have hPv : ∀ x : Config (Site Lhat) q, Phat.mulVec v x =
          if isZeroOutside (L := L) hq x then P.mulVec v₀ (restrictCfg hL x) else 0 := by
        intro x
        simp only [Matrix.mulVec, dotProduct, Phat, Matrix.of_apply]
        by_cases hx : isZeroOutside (L := L) hq x
        · rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]
          rw [hsum_zero _ (fun y hy => by
            have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) :=
              fun h => hy (fun z hz => (h z hz).2)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul])]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hall : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ extendCfg hq y z = zeroFin :=
            fun z hz => ⟨hx z hz, extend_isZeroOutside hq y z hz⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hall h), restrict_extend hq hL]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) :=
            fun h => hx (fun z hz => (h z hz).1)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      have hL_eq : vecInner v (((E₀ : ℂ) • Phat).mulVec v) = vecInner v₀ (((E₀ : ℂ) • P).mulVec v₀) := by
        rw [Matrix.smul_mulVec, Matrix.smul_mulVec, vecInner_smul_right, vecInner_smul_right]
        congr 1
        unfold vecInner
        rw [hsum_zero _ (fun x hx => by rw [hPv x, ite_eq_right_iff.mpr (fun h => absurd h hx), mul_zero])]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hPv (extendCfg hq x), ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq x) h),
            restrict_extend hq hL]
      have hR_eq : vecInner v ((Phat * Hhat.toMatrix * Phat).mulVec v) =
          vecInner v₀ ((P * H.toMatrix * P).mulVec v₀) := by
        rw [vecInner_sandwich Phat Hhat.toMatrix hPhat_proj.1,
            vecInner_sandwich P H.toMatrix hBand.p_proj.1]
        have hH_on_Pv : Hhat.toMatrix.mulVec (Phat.mulVec v) = H_emb.mulVec (Phat.mulVec v) := by
          have h0 : H_pad.mulVec (Phat.mulVec v) = 0 := by
            rw [Matrix.mulVec_mulVec, hHpad_Phat, Matrix.zero_mulVec]
          rw [hHhat_eq, Matrix.add_mulVec, h0, add_zero]
        rw [hH_on_Pv]
        unfold vecInner
        rw [hsum_zero _ (fun x hx => by rw [hPv x, ite_eq_right_iff.mpr (fun h => absurd h hx), star_zero, zero_mul])]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hPv (extendCfg hq x), ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq x) h),
            restrict_extend hq hL]
        congr 1
        change ∑ y, H_emb (extendCfg hq x) y * Phat.mulVec v y = ∑ y, H.toMatrix x y * P.mulVec v₀ y
        rw [hsum_zero _ (fun y hy => by rw [hPv y, ite_eq_right_iff.mpr (fun h => absurd h hy), mul_zero])]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        dsimp only [H_emb, Matrix.of_apply]
        have hall : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → extendCfg hq x z = extendCfg hq y z :=
          fun z hz => (extend_isZeroOutside hq x z hz).trans (extend_isZeroOutside hq y z hz).symm
        rw [ite_eq_left_iff.mpr (fun h => absurd hall h), restrict_extend hq hL, restrict_extend hq hL,
            hPv (extendCfg hq y), ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq y) h),
            restrict_extend hq hL]
      rw [hL_eq, hR_eq]
      have hPHP_h : (P * H.toMatrix * P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hBand.p_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
      have hEL_h : ((E₀ : ℂ) • P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hBand.p_proj.1.eq]
      exact (matrixLe_iff_quad hEL_h hPHP_h).mp hBand.band_lo v₀
    · -- band_hi: Phat * Hhat * Phat ≤ (E₀ + w) • Phat
      have hL_h : (Phat * Hhat.toMatrix * Phat).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hPhat_proj.1.eq, hHhat_herm.eq, Matrix.mul_assoc]
      have hR_h : (((E₀ + w : ℝ) : ℂ) • Phat).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPhat_proj.1.eq]
      rw [matrixLe_iff_quad hL_h hR_h]
      intro v
      let v₀ : Config (Site L) q → ℂ := fun x => v (extendCfg hq x)
      have hPv : ∀ x : Config (Site Lhat) q, Phat.mulVec v x =
          if isZeroOutside (L := L) hq x then P.mulVec v₀ (restrictCfg hL x) else 0 := by
        intro x
        simp only [Matrix.mulVec, dotProduct, Phat, Matrix.of_apply]
        by_cases hx : isZeroOutside (L := L) hq x
        · rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]
          rw [hsum_zero _ (fun y hy => by
            have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) :=
              fun h => hy (fun z hz => (h z hz).2)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul])]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hall : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ extendCfg hq y z = zeroFin :=
            fun z hz => ⟨hx z hz, extend_isZeroOutside hq y z hz⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hall h), restrict_extend hq hL]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) :=
            fun h => hx (fun z hz => (h z hz).1)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
      have hR_eq : vecInner v ((((E₀ + w : ℝ) : ℂ) • Phat).mulVec v) =
          vecInner v₀ ((((E₀ + w : ℝ) : ℂ) • P).mulVec v₀) := by
        rw [Matrix.smul_mulVec, Matrix.smul_mulVec, vecInner_smul_right, vecInner_smul_right]
        congr 1
        unfold vecInner
        rw [hsum_zero _ (fun x hx => by rw [hPv x, ite_eq_right_iff.mpr (fun h => absurd h hx), mul_zero])]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hPv (extendCfg hq x), ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq x) h),
            restrict_extend hq hL]
      have hL_eq : vecInner v ((Phat * Hhat.toMatrix * Phat).mulVec v) =
          vecInner v₀ ((P * H.toMatrix * P).mulVec v₀) := by
        rw [vecInner_sandwich Phat Hhat.toMatrix hPhat_proj.1,
            vecInner_sandwich P H.toMatrix hBand.p_proj.1]
        have hH_on_Pv : Hhat.toMatrix.mulVec (Phat.mulVec v) = H_emb.mulVec (Phat.mulVec v) := by
          have h0 : H_pad.mulVec (Phat.mulVec v) = 0 := by
            rw [Matrix.mulVec_mulVec, hHpad_Phat, Matrix.zero_mulVec]
          rw [hHhat_eq, Matrix.add_mulVec, h0, add_zero]
        rw [hH_on_Pv]
        unfold vecInner
        rw [hsum_zero _ (fun x hx => by rw [hPv x, ite_eq_right_iff.mpr (fun h => absurd h hx), star_zero, zero_mul])]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hPv (extendCfg hq x), ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq x) h),
            restrict_extend hq hL]
        congr 1
        change ∑ y, H_emb (extendCfg hq x) y * Phat.mulVec v y = ∑ y, H.toMatrix x y * P.mulVec v₀ y
        rw [hsum_zero _ (fun y hy => by rw [hPv y, ite_eq_right_iff.mpr (fun h => absurd h hy), mul_zero])]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        dsimp only [H_emb, Matrix.of_apply]
        have hall : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → extendCfg hq x z = extendCfg hq y z :=
          fun z hz => (extend_isZeroOutside hq x z hz).trans (extend_isZeroOutside hq y z hz).symm
        rw [ite_eq_left_iff.mpr (fun h => absurd hall h), restrict_extend hq hL, restrict_extend hq hL,
            hPv (extendCfg hq y), ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq y) h),
            restrict_extend hq hL]
      rw [hL_eq, hR_eq]
      have hPHP_h : (P * H.toMatrix * P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hBand.p_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
      have hER_h : (((E₀ + w : ℝ) : ℂ) • P).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hBand.p_proj.1.eq]
      exact (matrixLe_iff_quad hPHP_h hER_h).mp hBand.band_hi v₀
    · -- gap_bound: (E₀ + w + Δ) • (1 - Phat) ≤ (1 - Phat) * Hhat * (1 - Phat)
      have hQhat := isOrthProj_sub_one hPhat_proj
      have hL_h : (((E₀ + w + Δ : ℝ) : ℂ) • (1 - Phat)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQhat.1.eq]
      have hR_h : ((1 - Phat) * Hhat.toMatrix * (1 - Phat)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hQhat.1.eq, hHhat_herm.eq, Matrix.mul_assoc]
      rw [matrixLe_iff_quad hL_h hR_h]
      intro v
      -- Split u = (1 - Phat) v by outside configuration s : Config outsideSites q!
      let u := (1 - Phat).mulVec v
      rw [vecInner_sandwich (1 - Phat) Hhat.toMatrix hQhat.1]
      have hL_eval : (vecInner v ((((E₀ + w + Δ : ℝ) : ℂ) • (1 - Phat)).mulVec v)).re =
          (E₀ + w + Δ) * vecNormSq u := by
        rw [Matrix.smul_mulVec, vecInner_smul_right]
        have hq : vecInner v ((1 - Phat).mulVec v) = (vecNormSq u : ℂ) := by
          dsimp only [u]; rw [← vecInner_self ((1 - Phat).mulVec v), vecInner_mulVec_left,
              hQhat.1.eq, Matrix.mulVec_mulVec, hQhat.2]
        rw [hq]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hL_eval]
      -- Reindex Config (Site Lhat) q ≃ Config (Site L) q × Config outsideSites q
      let eAll : Config (Site L) q × Config outsideSites q ≃ Config (Site Lhat) q := {
        toFun := fun p z =>
          if hz : z.1.val < L ∧ z.2.val < L then
            p.1 (⟨z.1.val, hz.1⟩, ⟨z.2.val, hz.2⟩)
          else p.2 ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        invFun := fun x => (restrictCfg hL x, fun z => x z.1)
        left_inv := fun ⟨cIn, cOut⟩ => by
          ext z
          · simp [restrictCfg, padSite, z.1.isLt, z.2.isLt]
          · have hz := (Finset.mem_filter.mp z.2).2
            have hnot : ¬(z.1.1.val < L ∧ z.1.2.val < L) := by omega
            simp [hnot]
        right_inv := fun x => by
          funext z; dsimp only; split_ifs with hz
          · rfl
          · rfl
      }
      -- Slice Hhat = H_emb + H_pad over s : Config outsideSites q
      have hH_slice : (vecInner u (Hhat.toMatrix.mulVec u)).re =
          ∑ s : Config outsideSites q,
            ((vecInner (fun x => u (eAll (x, s))) (H.toMatrix.mulVec (fun x => u (eAll (x, s))))).re +
             ((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) *
               (w + Δ) * vecNormSq (fun x => u (eAll (x, s)))) := by
        rw [hHhat_eq, Matrix.add_mulVec, vecInner_add_right, Complex.add_re]
        have h1 : (vecInner u (H_emb.mulVec u)).re =
            ∑ s : Config outsideSites q,
              (vecInner (fun x => u (eAll (x, s))) (H.toMatrix.mulVec (fun x => u (eAll (x, s))))).re := by
          have hc : vecInner u (H_emb.mulVec u) =
              ∑ s : Config outsideSites q,
                vecInner (fun x => u (eAll (x, s))) (H.toMatrix.mulVec (fun x => u (eAll (x, s)))) := by
            unfold vecInner
            rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun x _ => ?_))
            congr 1
            simp only [Matrix.mulVec, dotProduct]
            rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type, Finset.sum_comm]
            rw [Finset.sum_eq_single s]
            · refine Finset.sum_congr rfl (fun y _ => ?_)
              congr 1
              dsimp only [H_emb, Matrix.of_apply]
              have hcond : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → eAll (x, s) z = eAll (y, s) z := by
                intro z hz
                have hnot : ¬(z.1.val < L ∧ z.2.val < L) := by omega
                simp [eAll, hnot]
              rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
              have hr1 : restrictCfg hL (eAll (x, s)) = x := by
                funext w; simp [restrictCfg, padSite, eAll, w.1.isLt, w.2.isLt]
              have hr2 : restrictCfg hL (eAll (y, s)) = y := by
                funext w; simp [restrictCfg, padSite, eAll, w.1.isLt, w.2.isLt]
              rw [hr1, hr2]
            · intro s' _ hs'
              refine Finset.sum_eq_zero (fun y _ => ?_)
              dsimp only [H_emb, Matrix.of_apply]
              have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → eAll (x, s) z = eAll (y, s') z) := by
                intro h; apply hs'; funext z
                have hz := (Finset.mem_filter.mp z.2).2
                have hnotz : ¬(z.1.1.val < L ∧ z.1.2.val < L) := by omega
                have hzz := h z.1 hz
                simpa [eAll, hnotz] using hzz.symm
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
            · intro h; exact absurd (Finset.mem_univ s) h
          rw [hc, Complex.re_sum]
        have h2 : (vecInner u (H_pad.mulVec u)).re =
            ∑ s : Config outsideSites q,
              ((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) *
                (w + Δ) * vecNormSq (fun x => u (eAll (x, s))) := by
          have hc : vecInner u (H_pad.mulVec u) =
              ∑ s : Config outsideSites q,
                ((((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) *
                  (w + Δ) * vecNormSq (fun x => u (eAll (x, s))) : ℝ) : ℂ) := by
            unfold vecInner
            rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            have hterm : ∀ x : Config (Site L) q,
                star (u (eAll (x, s))) * H_pad.mulVec u (eAll (x, s)) =
                ((((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) *
                  (w + Δ) : ℝ) : ℂ) * ((‖u (eAll (x, s))‖ ^ 2 : ℝ) : ℂ) := by
              intro x
              have hdiag : H_pad.mulVec u (eAll (x, s)) =
                  ((penaltyCount (eAll (x, s)) : ℝ) * (w + Δ) : ℝ) * u (eAll (x, s)) := by
                simp only [Matrix.mulVec, dotProduct, H_pad, Matrix.of_apply]
                rw [Finset.sum_eq_single (eAll (x, s))]
                · simp
                · intro y _ hy; simp [hy.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hcnt : penaltyCount (eAll (x, s)) =
                  (outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card := by
                dsimp only [penaltyCount]
                congr 1; ext z
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hz, hne⟩
                  have hz' := (Finset.mem_filter.mp hz).2
                  have hnotz : ¬(z.1.val < L ∧ z.2.val < L) := by omega
                  exact ⟨hz, hz, by simpa [eAll, hnotz] using hne⟩
                · rintro ⟨hz, _, hne⟩
                  have hz' := (Finset.mem_filter.mp hz).2
                  have hnotz : ¬(z.1.val < L ∧ z.2.val < L) := by omega
                  exact ⟨hz, by simpa [eAll, hnotz] using hne⟩
              rw [hdiag, hcnt]
              have hnc : star (u (eAll (x, s))) * u (eAll (x, s)) = ((‖u (eAll (x, s))‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              calc star (u (eAll (x, s))) * (((_ : ℝ) : ℂ) * u (eAll (x, s)))
                  = ((_ : ℝ) : ℂ) * (star (u (eAll (x, s))) * u (eAll (x, s))) := by ring
                _ = ((_ : ℝ) : ℂ) * ((‖u (eAll (x, s))‖ ^ 2 : ℝ) : ℂ) := by rw [hnc]
            simp_rw [hterm]
            rw [← Finset.mul_sum]
            unfold vecNormSq; push_cast; rfl
          rw [hc, Complex.re_sum]
          refine Finset.sum_congr rfl (fun s _ => by rw [Complex.ofReal_re])
        rw [h1, h2, ← Finset.sum_add_distrib]
      have hnorm_slice : vecNormSq u = ∑ s : Config outsideSites q, vecNormSq (fun x => u (eAll (x, s))) := by
        unfold vecNormSq
        rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type, Finset.sum_comm]
      -- Lower bound H ≥ E₀ • 1 on all of Config (Site L) q (from band_lo and gap_bound)
      have hH_ge_E₀ : ∀ f : Config (Site L) q → ℂ,
          E₀ * vecNormSq f ≤ (vecInner f (H.toMatrix.mulVec f)).re := by
        intro f
        let fa := P.mulVec f
        let fb := (1 - P).mulVec f
        have hsplit : f = fa + fb := by dsimp [fa, fb]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
        have hfa : P.mulVec fa = fa := by dsimp [fa]; rw [Matrix.mulVec_mulVec, hBand.p_proj.2]
        have hfb : (1 - P).mulVec fb = fb := by
          dsimp [fb]; rw [Matrix.mulVec_mulVec, (isOrthProj_sub_one hBand.p_proj).2]
        have hPfb : P.mulVec fb = 0 := by
          dsimp [fb]; rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hBand.p_proj.2, sub_self, Matrix.zero_mulVec]
        have hcross : vecInner fa (H.toMatrix.mulVec fb) = 0 := by
          rw [← hfa, vecInner_mulVec_left, hBand.p_proj.1.eq, Matrix.mulVec_mulVec, ← hBand.comm,
              ← Matrix.mulVec_mulVec, hPfb, Matrix.mulVec_zero]; simp [vecInner]
        have hcross2 : vecInner fb (H.toMatrix.mulVec fa) = 0 := by
          have h1 := congr_arg star hcross
          rw [vecInner_conj_symm, vecInner_mulVec_left, hBand.h_herm.eq, star_zero] at h1
          exact h1
        have hH_split : (vecInner f (H.toMatrix.mulVec f)).re =
            (vecInner fa (H.toMatrix.mulVec fa)).re + (vecInner fb (H.toMatrix.mulVec fb)).re := by
          conv_lhs => rw [hsplit]
          rw [Matrix.mulVec_add, vecInner_add_left, vecInner_add_right, vecInner_add_right,
              hcross, hcross2, add_zero, zero_add, Complex.add_re]
        have hnorm_f : vecNormSq f = vecNormSq fa + vecNormSq fb := by
          have hab : vecInner fa fb = 0 := by
            rw [← hfa, vecInner_mulVec_left, hBand.p_proj.1.eq, hPfb]; simp [vecInner]
          conv_lhs => rw [hsplit]
          rw [vecNormSq_add, hab]; simp
        have hPHP_h : (P * H.toMatrix * P).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hBand.p_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
        have hQ_proj := isOrthProj_sub_one hBand.p_proj
        have hQHQ_h : ((1 - P) * H.toMatrix * (1 - P)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hQ_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
        have ha_ge : E₀ * vecNormSq fa ≤ (vecInner fa (H.toMatrix.mulVec fa)).re := by
          have hq := (matrixLe_iff_quad (by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
                hBand.p_proj.1.eq]) hPHP_h).mp hBand.band_lo fa
          rw [vecInner_sandwich P H.toMatrix hBand.p_proj.1, hfa, Matrix.smul_mulVec, hfa,
              vecInner_smul_right, vecInner_self] at hq
          simpa using hq
        have hb_ge : (E₀ + w + Δ) * vecNormSq fb ≤ (vecInner fb (H.toMatrix.mulVec fb)).re := by
          have hq := (matrixLe_iff_quad (by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
                hQ_proj.1.eq]) hQHQ_h).mp hBand.gap_bound fb
          rw [vecInner_sandwich (1 - P) H.toMatrix hQ_proj.1, hfb, Matrix.smul_mulVec, hfb,
              vecInner_smul_right, vecInner_self] at hq
          simpa using hq
        rw [hH_split, hnorm_f]
        have hnn := vecNormSq_nonneg fb
        nlinarith
      rw [hH_slice, hnorm_slice, Finset.mul_sum]
      refine Finset.sum_le_sum (fun s _ => ?_)
      by_cases hs0 : ∀ z : outsideSites, s z = zeroFin
      · -- Zero-outside slice: u_s ∈ Im (1 - P) so ⟨u_s, H u_s⟩ ≥ (E₀ + w + Δ) ‖u_s‖^2!
        have hPu0 : P.mulVec (fun x => u (eAll (x, s))) = 0 := by
          have hPhat_u : Phat.mulVec u = 0 := by
            dsimp only [u]; rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hPhat_proj.2, sub_self, Matrix.zero_mulVec]
          funext x
          have hx := congr_fun hPhat_u (eAll (x, s))
          simp only [Matrix.mulVec, dotProduct, Phat, Matrix.of_apply, Pi.zero_apply] at hx
          rw [hsum_zero _ (fun y hy => by
            have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → eAll (x, s) z = zeroFin ∧ y z = zeroFin) :=
              fun h => hy (fun z hz => (h z hz).2)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul])] at hx
          have hsimp : ∀ y : Config (Site L) q,
              (if ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → eAll (x, s) z = zeroFin ∧ extendCfg hq y z = zeroFin then
                P (restrictCfg hL (eAll (x, s))) (restrictCfg hL (extendCfg hq y)) else 0) * u (extendCfg hq y) =
              P x y * u (eAll (y, s)) := by
            intro y
            have hall : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) →
                eAll (x, s) z = zeroFin ∧ extendCfg hq y z = zeroFin := by
              intro z hz
              have hnotz : ¬(z.1.val < L ∧ z.2.val < L) := by omega
              refine ⟨?_, extend_isZeroOutside hq y z hz⟩
              simp only [eAll, Equiv.coe_fn_mk, hnotz, ↓reduceDIte]
              exact hs0 ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
            have hr1 : restrictCfg hL (eAll (x, s)) = x := by
              funext w; simp [restrictCfg, padSite, eAll, w.1.isLt, w.2.isLt]
            have heq_y : extendCfg hq y = eAll (y, s) := by
              funext z; unfold extendCfg; dsimp only [eAll, Equiv.coe_fn_mk]
              by_cases hz : z.1.val < L ∧ z.2.val < L
              · simp [hz]
              · simp [hz]
                exact (hs0 ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).symm
            rw [ite_eq_left_iff.mpr (fun h => absurd hall h), hr1, restrict_extend hq hL, heq_y]
          simp_rw [hsimp] at hx
          exact hx
        have h1mP_u : (1 - P).mulVec (fun x => u (eAll (x, s))) = fun x => u (eAll (x, s)) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPu0, sub_zero]
        have hQ_proj := isOrthProj_sub_one hBand.p_proj
        have hQHQ_h : ((1 - P) * H.toMatrix * (1 - P)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hQ_proj.1.eq, hBand.h_herm.eq, Matrix.mul_assoc]
        have hq := (matrixLe_iff_quad (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              hQ_proj.1.eq]) hQHQ_h).mp hBand.gap_bound (fun x => u (eAll (x, s)))
        rw [vecInner_sandwich (1 - P) H.toMatrix hQ_proj.1, h1mP_u, Matrix.smul_mulVec, h1mP_u,
            vecInner_smul_right, vecInner_self] at hq
        have hq' : (E₀ + w + Δ) * vecNormSq (fun x => u (eAll (x, s))) ≤
            (vecInner (fun x => u (eAll (x, s))) (H.toMatrix.mulVec (fun x => u (eAll (x, s))))).re := by
          simpa using hq
        have hnn : 0 ≤ ((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) *
            (w + Δ) * vecNormSq (fun x => u (eAll (x, s))) := by
          have := vecNormSq_nonneg (fun x => u (eAll (x, s)))
          positivity
        linarith
      · -- Nonzero outside slice: penalty card ≥ 1, and H ≥ E₀, so total ≥ E₀ + (w + Δ)!
        push Not at hs0
        obtain ⟨z₀, hz₀⟩ := hs0
        have hcard_ge1 : (1 : ℝ) ≤
            ((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) := by
          have hmem : z₀.1 ∈ outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin) :=
            Finset.mem_filter.mpr ⟨z₀.2, z₀.2, hz₀⟩
          exact_mod_cast Finset.one_le_card.mpr ⟨z₀.1, hmem⟩
        have hH_lo := hH_ge_E₀ (fun x => u (eAll (x, s)))
        have hnn := vecNormSq_nonneg (fun x => u (eAll (x, s)))
        have hpen_ge : (w + Δ) * vecNormSq (fun x => u (eAll (x, s))) ≤
            ((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) *
              (w + Δ) * vecNormSq (fun x => u (eAll (x, s))) := by
          have hwΔ : 0 ≤ w + Δ := by linarith
          have h1 : w + Δ ≤ ((outsideSites.filter (fun z => ∃ hz : z ∈ outsideSites, s ⟨z, hz⟩ ≠ zeroFin)).card : ℝ) * (w + Δ) := by
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 hnn
        linarith
  refine ⟨Hhat, Phat, Vhat, (fun _ _ => rfl), hBand_hat, hIso_hat, ?_, ?_⟩
  · -- Correctability transfer: IsCorrectable P Q → IsCorrectable Phat Qhat
    intro Qhat Q hCorr Ohat
    -- Restrict Ohat to Q by pinning all sites in Qhat \ padSite(Q) to zeroFin
    let O : SpinOp Q q := Matrix.of (fun c₁ c₂ =>
      Ohat (fun z => if hz : z.1.1.val < L ∧ z.1.2.val < L then
                       c₁ ⟨(⟨z.1.1.val, hz.1⟩, ⟨z.1.2.val, hz.2⟩),
                           Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
                     else zeroFin)
           (fun z => if hz : z.1.1.val < L ∧ z.1.2.val < L then
                       c₂ ⟨(⟨z.1.1.val, hz.1⟩, ⟨z.1.2.val, hz.2⟩),
                           Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
                     else zeroFin))
    obtain ⟨c, hc⟩ := hCorr O
    refine ⟨c, ?_⟩
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hiff : (isZeroOutside (L := L) hq x ∧ isZeroOutside (L := L) hq y) ↔
        (∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ y z = zeroFin) :=
      ⟨fun ⟨hx, hy⟩ z hz => ⟨hx z hz, hy z hz⟩,
       fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩⟩
    by_cases hxy : isZeroOutside (L := L) hq x ∧ isZeroOutside (L := L) hq y
    · -- Restrict both sums to zero-outside configurations
      have hLHS : ∑ u : Config (Site Lhat) q,
          (∑ v : Config (Site Lhat) q, Phat x v * embedOp Qhat Ohat v u) * Phat u y =
          (P * embedOp Q O * P) (restrictCfg hL x) (restrictCfg hL y) := by
        rw [hsum_zero _ (fun u hu => by
          dsimp only [Phat, Matrix.of_apply]
          have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → u z = zeroFin ∧ y z = zeroFin) :=
            fun h => hu (fun z hz => (h z hz).1)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero])]
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hPuy : Phat (extendCfg hq u) y = P u (restrictCfg hL y) := by
          dsimp only [Phat, Matrix.of_apply]
          have hall : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → extendCfg hq u z = zeroFin ∧ y z = zeroFin :=
            fun z hz => ⟨extend_isZeroOutside hq u z hz, hxy.2 z hz⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hall h), restrict_extend hq hL]
        rw [hPuy]
        congr 1
        rw [hsum_zero _ (fun v hv => by
          dsimp only [Phat, Matrix.of_apply]
          have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ v z = zeroFin) :=
            fun h => hv (fun z hz => (h z hz).2)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul])]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hPxv : Phat x (extendCfg hq v) = P (restrictCfg hL x) v := by
          dsimp only [Phat, Matrix.of_apply]
          have hall : ∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ extendCfg hq v z = zeroFin :=
            fun z hz => ⟨hxy.1 z hz, extend_isZeroOutside hq v z hz⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hall h), restrict_extend hq hL]
        have hOvu : embedOp Qhat Ohat (extendCfg hq v) (extendCfg hq u) = embedOp Q O v u := by
          dsimp only [embedOp, Matrix.of_apply, O]
          have hcond_iff : (∀ z : Site Lhat, z ∉ Qhat → extendCfg hq v z = extendCfg hq u z) ↔
              (∀ z : Site L, z ∉ Q → v z = u z) := by
            constructor
            · intro h z hz
              have hz' : padSite hL z ∉ Qhat := fun hm =>
                hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              have he := h (padSite hL z) hz'
              simpa [extendCfg, padSite, z.1.isLt, z.2.isLt] using he
            · intro h z hz
              by_cases hz_in : z.1.val < L ∧ z.2.val < L
              · let z' : Site L := (⟨z.1.val, hz_in.1⟩, ⟨z.2.val, hz_in.2⟩)
                have hz'_not : z' ∉ Q := fun hm => hz (Finset.mem_filter.mp hm).2
                simpa [extendCfg, hz_in] using h z' hz'_not
              · exact (extend_isZeroOutside hq v z (by omega)).trans
                      (extend_isZeroOutside hq u z (by omega)).symm
          by_cases hcond : ∀ z : Site L, z ∉ Q → v z = u z
          · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond_iff.mpr hcond) h),
                ite_eq_left_iff.mpr (fun h => absurd hcond h)]
            rfl
          · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond_iff.mp h) hcond),
                ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        rw [hPxv, hOvu]
      rw [hLHS, hc]
      dsimp only [Phat, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hxy) h)]; simp
    · conv_rhs => dsimp only [Phat, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hxy), mul_zero]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hx : isZeroOutside (L := L) hq x
      · have hy : ¬ isZeroOutside (L := L) hq y := fun h => hxy ⟨hx, h⟩
        dsimp only [Phat, Matrix.of_apply]
        have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → u z = zeroFin ∧ y z = zeroFin) :=
          fun h => hy (fun z hz => (h z hz).2)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
      · have hzero : ∑ v : Config (Site Lhat) q, Phat x v * embedOp Qhat Ohat v u = 0 := by
          refine Finset.sum_eq_zero (fun v _ => ?_)
          dsimp only [Phat, Matrix.of_apply]
          have hnot : ¬(∀ z : Site Lhat, (L ≤ z.1.val ∨ L ≤ z.2.val) → x z = zeroFin ∧ v z = zeroFin) :=
            fun h => hx (fun z hz => (h z hz).1)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
        rw [hzero, zero_mul]
  · -- Exterior decoder transfer: dec ∘ Tr_{outside \ Qhat}
    intro Qhat Q dec
    let R_out : Finset (Site Lhat) := outsideSites \ Qhat
    let idxEquiv := Fintype.equivFin (Fin dec.numKraus × Config R_out q)
    let restrQ : Config {z : Site Lhat // z ∉ Qhat} q → Config {z : Site L // z ∉ Q} q :=
      fun c z => c ⟨padSite hL z.1, fun hm => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
    let dechat : CPTPMap (Config {z : Site Lhat // z ∉ Qhat} q) (Fin D) := {
      numKraus := Fintype.card (Fin dec.numKraus × Config R_out q)
      kraus := fun k =>
        let as := idxEquiv.symm k
        Matrix.of (fun d c =>
          if ∀ z : R_out, c ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = as.2 z then
            dec.kraus as.1 d (restrQ c)
          else 0)
      trace_preserving := by
        ext c₁ c₂
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        let g : Fin dec.numKraus × Config R_out q → ℂ := fun p =>
          ∑ j : Fin D,
            star (if ∀ z : R_out, c₁ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = p.2 z then dec.kraus p.1 j (restrQ c₁) else 0) *
            (if ∀ z : R_out, c₂ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = p.2 z then dec.kraus p.1 j (restrQ c₂) else 0)
        change ∑ k, g (idxEquiv.symm k) = _
        rw [Equiv.sum_comp idxEquiv.symm, Fintype.sum_prod_type]
        dsimp only [g]
        rw [Finset.sum_comm]
        -- Fix s : Config R_out q: only s = c₁|_R_out can contribute
        let s₁ : Config R_out q := fun z => c₁ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩
        rw [Finset.sum_eq_single s₁]
        · by_cases hR : ∀ z : R_out, c₁ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = c₂ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩
          · have hterm : ∀ a : Fin dec.numKraus,
                ∑ d : Fin D,
                  star (if ∀ z : R_out, c₁ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = s₁ z then dec.kraus a d (restrQ c₁) else 0) *
                  (if ∀ z : R_out, c₂ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = s₁ z then dec.kraus a d (restrQ c₂) else 0) =
                ((dec.kraus a)ᴴ * dec.kraus a) (restrQ c₁) (restrQ c₂) := by
              intro a
              have hc1 : ∀ z : R_out, c₁ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = s₁ z := fun _ => rfl
              have hc2 : ∀ z : R_out, c₂ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = s₁ z := fun z => (hR z).symm
              simp_rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h),
                       ite_eq_left_iff.mpr (fun h => absurd hc2 h)]
              rfl
            simp_rw [hterm]
            have htp := congr_fun (congr_fun dec.trace_preserving (restrQ c₁)) (restrQ c₂)
            simp only [Matrix.sum_apply, Matrix.one_apply] at htp
            rw [htp, Matrix.one_apply]
            have hiff : restrQ c₁ = restrQ c₂ ↔ c₁ = c₂ := by
              constructor
              · intro h; funext z
                by_cases hz_in : z.1.1.val < L ∧ z.1.2.val < L
                · let z' : Site L := (⟨z.1.1.val, hz_in.1⟩, ⟨z.1.2.val, hz_in.2⟩)
                  have hz'_not : z' ∉ Q := fun hm => z.2 (Finset.mem_filter.mp hm).2
                  simpa [restrQ, padSite] using congr_fun h ⟨z', hz'_not⟩
                · have hzR : z.1 ∈ R_out := Finset.mem_sdiff.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, z.2⟩
                  exact hR ⟨z.1, hzR⟩
              · intro h; subst h; rfl
            by_cases hc : c₁ = c₂
            · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hc) h),
                  ite_eq_left_iff.mpr (fun h => absurd hc h)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hc),
                  ite_eq_right_iff.mpr (fun h => absurd h hc)]
          · have hne : c₁ ≠ c₂ := fun h => hR (fun z => by rw [h])
            rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun h => absurd h hne)]
            refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun d _ => ?_))
            have hnot : ¬(∀ z : R_out, c₂ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = s₁ z) :=
              fun h => hR (fun z => (h z).symm)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
        · intro s _ hs
          refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun d _ => ?_))
          have hnot : ¬(∀ z : R_out, c₁ ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = s z) :=
            fun h => hs (funext (fun z => (h z).symm))
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ s₁) h
    }
    refine ⟨dechat, ?_⟩
    -- Prove entFidelity Vhat Qhat dechat = entFidelity V Q dec
    unfold entFidelity
    congr 1
    -- Both sides equal ⟨Ψ_hat, E_hat Ψ_hat⟩ vs ⟨Ψ, E Ψ⟩; Vhat vanishes off isZeroOutside!
    unfold vecInner
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [hsum_zero _ (fun x hx => Finset.sum_eq_zero (fun b _ => by
      simp [purifiedState, Vhat, hx]))]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hΨhat_x : purifiedState Vhat (extendCfg hq x, b) = purifiedState V (x, b) := by
      simp only [purifiedState, Vhat, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq x) h), restrict_extend hq hL]
    rw [hΨhat_x]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hsum_zero _ (fun y hy => Finset.sum_eq_zero (fun f _ => by
      simp [purifiedState, Vhat, hy]))]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun f _ => ?_))
    have hΨhat_y : purifiedState Vhat (extendCfg hq y, f) = purifiedState V (y, f) := by
      simp only [purifiedState, Vhat, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr (fun h => absurd (extend_isZeroOutside hq y) h), restrict_extend hq hL]
    rw [hΨhat_y]
    congr 1
    -- Show approxPinOp Qhat dechat (extendCfg x, b) (extendCfg y, f) = approxPinOp Q dec (x, b) (y, f)
    dsimp only [approxPinOp, embedExtOp, Matrix.of_apply]
    have hcond_iff : (∀ z ∈ Qhat, extendCfg hq x z = extendCfg hq y z) ↔ (∀ z ∈ Q, x z = y z) := by
      constructor
      · intro h z hz
        have h1 := h (padSite hL z) (Finset.mem_filter.mp hz).2
        simpa [extendCfg, padSite, z.1.isLt, z.2.isLt] using h1
      · intro h z hz
        by_cases hz_in : z.1.val < L ∧ z.2.val < L
        · let z' : Site L := (⟨z.1.val, hz_in.1⟩, ⟨z.2.val, hz_in.2⟩)
          have hz'_in : z' ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          simpa [extendCfg, hz_in] using h z' hz'_in
        · exact (extend_isZeroOutside hq x z (by omega)).trans
                (extend_isZeroOutside hq y z (by omega)).symm
    by_cases hQ : ∀ z ∈ Q, x z = y z
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond_iff.mpr hQ) h),
          ite_eq_left_iff.mpr (fun h => absurd hQ h)]
      unfold CPTPMap.dualTensorId
      simp only [Matrix.sum_apply]
      dsimp only [dechat]
      let g : Fin dec.numKraus × Config R_out q → ℂ := fun p =>
        (((Matrix.of (fun d c => if ∀ z : R_out, c ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = p.2 z then dec.kraus p.1 d (restrQ c) else 0))ᴴ ⊗ₖ
          (1 : Matrix (Fin D) (Fin D) ℂ)) *
          ketBra (maxEntangled D) (maxEntangled D) *
          ((Matrix.of (fun d c => if ∀ z : R_out, c ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ = p.2 z then dec.kraus p.1 d (restrQ c) else 0)) ⊗ₖ
            (1 : Matrix (Fin D) (Fin D) ℂ)))
          ((fun z : {z : Site Lhat // z ∉ Qhat} => extendCfg hq x z.1), b)
          ((fun z : {z : Site Lhat // z ∉ Qhat} => extendCfg hq y z.1), f)
      change ∑ k, g (idxEquiv.symm k) = _
      rw [Equiv.sum_comp idxEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only [g]
      let s0 : Config R_out q := fun _ => zeroFin
      rw [Finset.sum_eq_single s0]
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun f₁ _ => ?_))
        have hx0 : ∀ z : R_out, extendCfg hq x z.1 = s0 z := fun z =>
          extend_isZeroOutside hq x z.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp z.2).1).2
        have hy0 : ∀ z : R_out, extendCfg hq y z.1 = s0 z := fun z =>
          extend_isZeroOutside hq y z.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp z.2).1).2
        have hrx : restrQ (fun z : {z : Site Lhat // z ∉ Qhat} => extendCfg hq x z.1) =
            fun z : {z : Site L // z ∉ Q} => x z.1 := by
          funext z; simp [restrQ, extendCfg, padSite, z.1.1.isLt, z.1.2.isLt]
        have hry : restrQ (fun z : {z : Site Lhat // z ∉ Qhat} => extendCfg hq y z.1) =
            fun z : {z : Site L // z ∉ Q} => y z.1 := by
          funext z; simp [restrQ, extendCfg, padSite, z.1.1.isLt, z.1.2.isLt]
        simp_rw [ite_eq_left_iff.mpr (fun h => absurd hx0 h),
                 ite_eq_left_iff.mpr (fun h => absurd hy0 h), hrx, hry]
      · intro s _ hs
        refine Finset.sum_eq_zero (fun a _ => ?_)
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        refine Finset.sum_eq_zero (fun d₁ _ => Finset.sum_eq_zero (fun f₁ _ => ?_))
        have hnot : ¬(∀ z : R_out, extendCfg hq y z.1 = s z) := fun h => by
          apply hs; funext z
          exact (h z).symm.trans (extend_isZeroOutside hq y z.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp z.2).1).2)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ s0) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond_iff.mp h) hQ),
          ite_eq_right_iff.mpr (fun h => absurd h hQ)]

end QuantumStorageAreaLaw
