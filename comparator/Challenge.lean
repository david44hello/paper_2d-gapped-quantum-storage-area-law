-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QuantumStorageAreaLaw.Defs.Lattice
public import QuantumStorageAreaLaw.Defs.QuantumSpin
public import QuantumStorageAreaLaw.Defs.Entropy

/-!
# Formalized statements of the paper

Contains the 22 main theorems, propositions, corollaries, lemmas, and remarks formalized in
Lean 4 for the paper *Gapped 2D Systems Cannot Hide Growing Memory from Macroscopic Squares,
and Bounded Degeneracy Forces an Area Law* (numbered to match the standing paper text):

- Fourteen theorems are proved completely unconditionally from Mathlib alone, including
  Theorem 1.1(3) / Proposition 4.12 (the range-two commuting-projector planar surface-code
  sharpness construction on open grids and periodic tori for every $q \ge 2$), Theorem 2.2
  Step 1 exterior spectral energy compression, Theorem 3.3 variable-padding schedule,
  Lemmas 4.2, 4.3, 4.4, 4.8, 4.9, Remark 4.11 (including an unconditional 4-state CPTP
  channel proof of $F_e \ge 1 - 2\eta$), and Lemmas 5.3, 5.4, 5.5, 5.6, 5.10.
- Two theorems (`cor_3_4_symm_diff_and_contour`, `lem_5_8_frame`) combine unconditional
  combinatorial/operator bounds with standard finite-dimensional von Neumann entropy properties
  (`QuantumEntropyLaws`).
- Six theorems are proved conditionally with explicit named hypotheses for the paper's
  analytic dynamical and entropic inputs (`AngularDecouplingInput`, `AFWContinuityInput`,
  `AllStatesAnalyticInput`, and `QuantumEntropyLaws`): Theorems 1.1, 1.1(1), 1.1(2), 1.2,
  1.3, and Lemma 4.10.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Section 2: Exterior spectral energy compression (Theorem 2.2, Step 1) -/

theorem thm_2_2_step1_compression
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (K Q : Matrix β β ℂ) (V : Matrix (α × β) (α × β) ℂ)
    (ω : α × β → ℂ) (E₀ Δ₀ C_V Λ_cut : ℝ)
    (hK_psd : K.PosSemidef)
    (hK_zero : ∃ φ₀ : β → ℂ, vecNormSq φ₀ = 1 ∧ K.mulVec φ₀ = 0)
    (hQ_proj : IsOrthProj Q)
    (hQK : Q * K = K * Q)
    (hK_hi : MatrixLe ((Λ_cut : ℂ) • (1 - Q)) ((1 - Q) * K * (1 - Q)))
    (hV_herm : V.IsHermitian)
    (hV_norm : OpNormLe V C_V)
    (hΔ₀ : 0 < Δ₀)
    (hC_V : 0 ≤ C_V)
    (hΛ : 10 * C_V + 10 * Δ₀ ≤ Λ_cut)
    (hRatio : 40 * C_V ^ 2 ≤ Δ₀ * Λ_cut)
    (hGS : HasUniqueGroundState ((1 : Matrix α α ℂ) ⊗ₖ K + V) ω E₀ Δ₀) :
    let H_tot := (1 : Matrix α α ℂ) ⊗ₖ K + V
    let Q_tot := (1 : Matrix α α ℂ) ⊗ₖ Q
    let H_comp := Q_tot * H_tot * Q_tot
    vecNorm ((1 - Q_tot).mulVec ω) ≤ C_V / (Λ_cut - C_V) ∧
    ∃ (ω_comp : α × β → ℂ) (E_comp : ℝ),
      vecNormSq ω_comp = 1 ∧
      Q_tot.mulVec ω_comp = ω_comp ∧
      H_comp.mulVec ω_comp = (E_comp : ℂ) • ω_comp ∧
      E₀ ≤ E_comp ∧
      E_comp ≤ E₀ + 10 * C_V ^ 2 / Λ_cut ∧
      (∀ x : α × β → ℂ, Q_tot.mulVec x = x → vecInner ω_comp x = 0 →
        (E_comp + (3 / 4 : ℝ) * Δ₀) * vecNormSq x ≤ (vecInner x (H_comp.mulVec x)).re) ∧
      pureTraceDist ω_comp ω ≤
        Real.sqrt (40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut)) + 2 * C_V / (Λ_cut - C_V) := by
  sorry

/-! ## Section 3: Variable-padding schedule and contour-XOR engines -/

theorem thm_3_3_variable_padding :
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
  sorry

theorem cor_3_4_symm_diff_and_contour (q : ℕ) (ent : QuantumEntropyLaws q) :
    (∀ {L D : ℕ} (ψ : Config (Site L) q × Fin D → ℂ) (U V : Finset (Site L)),
      vecNormSq ψ = 1 →
      ent.S ψ (symmDiff U V, false) ≤ ent.S ψ (U, false) + ent.S ψ (V, false)) ∧
    (∀ (L : ℕ) (A : Finset (Site L)) (i j : Fin (L + 1)),
      Even (dualVertexDeg L A i j)) := by
  sorry

/-! ## Section 4: Storage bounds, pins, padding, checkerboard, and sharpness -/

theorem lem_4_2_exact_pin
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (hD : 1 ≤ D) (H P : SpinOp Λ q) (Δ : ℝ)
    (V : Matrix (Config Λ q) (Fin D) ℂ) (Q : Finset Λ)
    (hBand : HasGappedBand H P 0 0 Δ D)
    (hΔ : 0 < Δ)
    (hIso : RangeIsometry V P)
    (hCorr : IsCorrectable P Q) :
    ∃ E : Matrix (Config {z : Λ // z ∉ Q} q × Fin D)
                 (Config {z : Λ // z ∉ Q} q × Fin D) ℂ,
      let E_full := embedExtOp Q E
      let PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
      let Ψ := purifiedState V
      IsOrthProj E ∧
      E_full * PF = PF * E_full ∧
      PF * E_full * PF = ketBra Ψ Ψ ∧
      HasUniqueGroundState (H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + (Δ : ℂ) • (1 - E_full)) Ψ 0 Δ := by
  sorry

theorem lem_4_3_padding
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
  sorry

theorem lem_4_4_checkerboard_separation
    (geom : Geometry) (L l sStar : ℕ)
    (hl : 2 ≤ l) (hs : 1 ≤ sStar) (hsl : sStar < l) (hL : 102 * l ≤ L) :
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
  sorry

theorem thm_1_1_exact_storage
    (q ρ : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J Δ) Δ Δ ent) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (geom : Geometry) (L R D : ℕ) (E₀ : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin D) ℂ),
        1 ≤ R → R ≤ L → 1 ≤ D →
        HasGappedBand H.toMatrix P E₀ 0 Δ D →
        RangeIsometry V P →
        (∀ Q : Finset (Site L), IsSquare geom L R Q → IsCorrectable P Q) →
        Real.log (D : ℝ) ≤ C * ((L : ℝ) / (R : ℝ)) ^ 2 := by
  sorry

theorem thm_1_1_const_degeneracy
    (q ρ : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J Δ) Δ Δ ent) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : ℝ), 0 < c → c ≤ 1 →
      ∀ (geom : Geometry) (L R D : ℕ) (E₀ : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin D) ℂ),
        1 ≤ R → R ≤ L → 1 ≤ D →
        c * (L : ℝ) ≤ (R : ℝ) →
        HasGappedBand H.toMatrix P E₀ 0 Δ D →
        RangeIsometry V P →
        (∀ Q : Finset (Site L), IsSquare geom L R Q → IsCorrectable P Q) →
        (D : ℝ) ≤ Real.exp (C / c ^ 2) := by
  sorry

theorem thm_1_1_hamming_tradeoff
    (q ρ : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J Δ) Δ Δ ent) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (geom : Geometry) (L d D : ℕ) (E₀ : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin D) ℂ),
        1 ≤ L → 1 ≤ d → 1 ≤ D →
        HasGappedBand H.toMatrix P E₀ 0 Δ D →
        RangeIsometry V P →
        (∀ Q : Finset (Site L), Q.card < d → IsCorrectable P Q) →
        (Real.log (D : ℝ) / Real.log 2) * (d : ℝ) ≤ C' * ((L : ℝ) ^ 2) := by
  sorry

theorem thm_1_1_sharpness (geom : Geometry) (q L R : ℕ)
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
  sorry

theorem lem_4_8_approx_pin
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (hD : 1 ≤ D) (P : SpinOp Λ q) (V : Matrix (Config Λ q) (Fin D) ℂ)
    (Q : Finset Λ) (dec : CPTPMap (Config {z : Λ // z ∉ Q} q) (Fin D)) (ε : ℝ)
    (hIso : RangeIsometry V P)
    (hFid : 1 - ε ≤ entFidelity V Q dec) :
    let E := approxPinOp Q dec
    let Ψ := purifiedState V
    let PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
    E.PosSemidef ∧
    MatrixLe E 1 ∧
    (vecInner Ψ (E.mulVec Ψ)).re = entFidelity V Q dec ∧
    1 - ε ≤ (vecInner Ψ (E.mulVec Ψ)).re ∧
    ∀ a : Config Λ q × Fin D → ℂ,
      PF.mulVec a = a → vecInner Ψ a = 0 →
      (vecInner a (E.mulVec a)).re ≤ ε * vecNormSq a := by
  sorry

theorem lem_4_9_approx_spectral
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    (hD : 1 ≤ D) (H P : Matrix α α ℂ) (V : Matrix α (Fin D) ℂ)
    (E : Matrix (α × Fin D) (α × Fin D) ℂ)
    (w W Δ ε : ℝ)
    (hBand : HasGappedBand H P 0 w Δ D)
    (hIso : RangeIsometry V P)
    (hw : 0 ≤ w) (hwW : w ≤ W) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε)
    (hSmall : (W + Δ) * Real.sqrt ε ≤ Δ / 8)
    (hE_psd : E.PosSemidef)
    (hE_le : MatrixLe E 1)
    (hE_psi : 1 - ε ≤ (vecInner (purifiedState V) (E.mulVec (purifiedState V))).re)
    (hE_orth : ∀ a : α × Fin D → ℂ,
      (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)).mulVec a = a →
      vecInner (purifiedState V) a = 0 →
      (vecInner a (E.mulVec a)).re ≤ ε * vecNormSq a) :
    let h := Vᴴ * H * V
    let t := W + Δ
    let G := H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) -
             (1 : Matrix α α ℂ) ⊗ₖ h.transpose + (t : ℂ) • (1 - E)
    ∃ (u : α × Fin D → ℂ) (lam0 : ℝ),
      HasUniqueGroundState G u lam0 (Δ / 2) ∧
      pureTraceDist u (purifiedState V) ≤ 4 * t * Real.sqrt ε / Δ := by
  sorry

theorem lem_4_10_cmi_transfer
    {q L D : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D)
    (ent : QuantumEntropyLaws q) (hAFW : AFWContinuityInput q ent)
    (ω ω' : Config (Site L) q × Fin D → ℂ)
    (X U : Finset (Site L)) (δ : ℝ)
    (hDisj : Disjoint X U)
    (hω : vecNormSq ω = 1) (hω' : vecNormSq ω' = 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hDist : pureTraceDist ω ω' ≤ δ) :
    |condMutualInfo (ent.S ω) (X, false) (∅, true) (U, false) -
     condMutualInfo (ent.S ω') (X, false) (∅, true) (U, false)| ≤
      4 * δ * min ((X.card : ℝ) * Real.log (q : ℝ)) (Real.log (D : ℝ)) + 4 * Real.log 2 := by
  sorry

theorem rem_4_11_pure_state_fidelity
    (D : ℕ) (hD : 1 ≤ D) (η : ℝ) (hη : 0 ≤ η) :
    (∀ N : CPTPMap (Fin D) (Fin D),
      (∀ ψ : Fin D → ℂ, vecNormSq ψ = 1 →
        1 - η ≤ (vecInner ψ ((N.apply (ketBra ψ ψ)).mulVec ψ)).re) →
      1 - 2 * η ≤ channelEntFidelity N) ∧
    (∀ F_e : ℝ,
      1 - η ≤ ((D : ℝ) * F_e + 1) / ((D : ℝ) + 1) →
      1 - (((D : ℝ) + 1) / (D : ℝ)) * η ≤ F_e ∧ 1 - 2 * η ≤ F_e) := by
  sorry

theorem thm_1_2_approx_storage
    (q ρ : ℕ) (J Δ W : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hJ : 0 < J) (hΔ : 0 < Δ) (hW : 0 ≤ W)
    (ent : QuantumEntropyLaws q)
    (hI1 : AngularDecouplingInput q ρ (max J (W + Δ)) (Δ / 2) (2 * W + Δ) ent)
    (hAFW : AFWContinuityInput q ent) :
    ∃ (C εStar : ℝ), 0 < C ∧ 0 < εStar ∧
      (∀ (geom : Geometry) (L R D : ℕ) (E₀ w ε : ℝ)
         (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
         (V : Matrix (Config (Site L) q) (Fin D) ℂ),
         1 ≤ R → R ≤ L → 1 ≤ D →
         0 ≤ w → w ≤ W → 0 ≤ ε → ε ≤ εStar →
         HasGappedBand H.toMatrix P E₀ w Δ D →
         RangeIsometry V P →
         (∀ Q : Finset (Site L), IsSquare geom L R Q →
           ∃ dec : CPTPMap (Config {z : Site L // z ∉ Q} q) (Fin D),
             1 - ε ≤ entFidelity V Q dec) →
         Real.log (D : ℝ) ≤
           C * ((L : ℝ) / (R : ℝ)) ^ 2 *
             (1 + Real.sqrt ε * min ((R : ℝ) ^ 2) (Real.log (D : ℝ)))) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ (L R D : ℕ) (ε : ℝ),
          1 ≤ R → 1 ≤ D → 0 ≤ ε →
          Real.log (D : ℝ) ≤
            C * ((L : ℝ) / (R : ℝ)) ^ 2 *
              (1 + Real.sqrt ε * min ((R : ℝ) ^ 2) (Real.log (D : ℝ))) →
          (ε ≤ c₁ * ((R : ℝ) ^ 4)⁻¹ ∨
           Real.sqrt ε * ((L : ℝ) / (R : ℝ)) ^ 2 ≤ c₁) →
          Real.log (D : ℝ) ≤ 2 * C * ((L : ℝ) / (R : ℝ)) ^ 2) ∧
      (∀ c : ℝ, 0 < c → c ≤ 1 →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (L R D : ℕ) (ε : ℝ),
            1 ≤ R → 1 ≤ D → 0 ≤ ε → ε ≤ ε₀ →
            c * (L : ℝ) ≤ (R : ℝ) →
            Real.log (D : ℝ) ≤
              C * ((L : ℝ) / (R : ℝ)) ^ 2 *
                (1 + Real.sqrt ε * min ((R : ℝ) ^ 2) (Real.log (D : ℝ))) →
            (D : ℝ) ≤ Real.exp (2 * C / c ^ 2)) := by
  sorry

/-! ## Section 5: Every ground state obeys an area law -/

theorem lem_5_3_packing
    {m g N : ℕ} (hm : m ≤ g) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (K K' : Fin N → Matrix (Fin m) (Fin m) ℂ)
    (hKh : ∀ k, (K k).IsHermitian) (hKn : ∀ k, OpNormLe (K k) 1)
    (hK'h : ∀ k, (K' k).IsHermitian) (hK'n : ∀ k, OpNormLe (K' k) 1)
    (hBad : ∀ k, ¬ OpNormLe (K k * K' k - K' k * K k) δ)
    (hCross : ∀ k l, k ≠ l → OpNormLe (K k * K' l - K' l * K k) (δ / 4)) :
    (N : ℝ) ≤ (1 + 16 / δ) ^ (2 * g ^ 2) := by
  sorry

theorem lem_5_4_near_diag (η : ℝ) (hη : 0 < η) (g : ℕ) (hg : 1 ≤ g) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ (m : ℕ), m ≤ g →
      ∀ (𝒦 : Set (Matrix (Fin m) (Fin m) ℂ)),
        (∀ K ∈ 𝒦, K.IsHermitian ∧ OpNormLe K 1) →
        (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, OpNormLe (K * K' - K' * K) δ₁) →
        ∃ U : Matrix (Fin m) (Fin m) ℂ,
          Uᴴ * U = 1 ∧
          ∀ K ∈ 𝒦, ∀ i j : Fin m, i ≠ j →
            ‖(Uᴴ * K * U) i j‖ ≤ η := by
  sorry

theorem lem_5_5_pins_all :
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (S₁ S₂ : Matrix α α ℂ)
      (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef),
      frobNormSq (S₁ - S₂) ≤
        hermTraceNorm (posSemidef_sq_sub_isHermitian h₁ h₂)) ∧
    (∀ {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q m : ℕ}
      (hm : 1 ≤ m) (P : SpinOp Λ q) (V : Matrix (Config Λ q) (Fin m) ℂ)
      (Z : Finset Λ) (η : ℝ),
      0 ≤ η →
      RangeIsometry V P →
      (∀ O : SpinOp Z q, O.IsHermitian → OpNormLe O 1 →
        ∀ i j : Fin m, i ≠ j →
          ‖vecInner (fun x => V x i) ((embedOp Z O).mulVec (fun x => V x j))‖ ≤ η) →
      let κ : ℝ := 2 * (m : ℝ) ^ 2 * η
      ∀ i : Fin m,
        ∃ E_ext : SpinOp {z : Λ // z ∉ Z} q,
          let E := embedComplOp Z E_ext
          let v : Fin m → Config Λ q → ℂ := fun j x => V x j
          IsOrthProj E_ext ∧
          1 - κ ≤ (vecInner (v i) (E.mulVec (v i))).re ∧
          (∀ j : Fin m, j ≠ i → (vecInner (v j) (E.mulVec (v j))).re ≤ κ) ∧
          OpNormLe (P * E * P - ketBra (v i) (v i)) ((m : ℝ) * Real.sqrt κ)) := by
  sorry

theorem lem_5_6_pinned_spectrum
    {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (H P E_i : Matrix α α ℂ) (v_i : α → ℂ)
    (w Δ τ₀ κ θ : ℝ)
    (hBand : HasGappedBand H P 0 w Δ m)
    (hE_proj : IsOrthProj E_i)
    (hv_unit : vecNormSq v_i = 1)
    (hv_in : P.mulVec v_i = v_i)
    (hΔ : 0 < Δ) (hτ0 : 0 < τ₀) (hτ1 : τ₀ ≤ 1 / 4)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hSmall : κ + 2 * θ ≤ 1 / 4)
    (hw0 : 0 ≤ w) (hw : w ≤ (τ₀ * Δ) / 4)
    (hExp : 1 - κ ≤ (vecInner v_i (E_i.mulVec v_i)).re)
    (hComp : OpNormLe (P * E_i * P - ketBra v_i v_i) θ) :
    let t := τ₀ * Δ
    (∃ (u_i : α → ℂ) (lam0 : ℝ),
      HasUniqueGroundState (H - (t : ℂ) • E_i) u_i lam0 (t / 2) ∧
      vecNorm (u_i - v_i) ≤ 2 * Real.sqrt 2 * (w / t + Real.sqrt κ)) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ t →
      let Hlam := H - (lam : ℂ) • E_i
      (∀ x : α → ℂ, P.mulVec x = x →
        (-lam) * vecNormSq x ≤ (vecInner x (Hlam.mulVec x)).re ∧
        (vecInner x (Hlam.mulVec x)).re ≤ w * vecNormSq x) ∧
      (∀ x : α → ℂ, P.mulVec x = 0 →
        (w + (3 / 4 : ℝ) * Δ) * vecNormSq x ≤ (vecInner x (Hlam.mulVec x)).re)) := by
  sorry

theorem lem_5_8_frame
    {q L m : ℕ} (hm : 1 ≤ m) (ent : QuantumEntropyLaws q)
    (P : SpinOp (Site L) q) (V : Matrix (Config (Site L) q) (Fin m) ℂ)
    (w_vec : Fin m → Config (Site L) q → ℂ)
    (hIso : RangeIsometry V P)
    (hw_unit : ∀ i, vecNormSq (w_vec i) = 1)
    (hw_in : ∀ i, P.mulVec (w_vec i) = w_vec i)
    (hw_close : ∀ i, vecNorm (w_vec i - fun x => V x i) ≤ 1 / (4 * Real.sqrt (m : ℝ))) :
    MatrixLe (((9 / 16 : ℝ) : ℂ) • P) (∑ i : Fin m, ketBra (w_vec i) (w_vec i)) ∧
    ∀ (v : Config (Site L) q → ℂ) (A : Finset (Site L)),
      vecNormSq v = 1 → P.mulVec v = v →
      ∃ M : ℝ,
        (∀ i : Fin m, ent.S (fun p : Config (Site L) q × Fin 1 => w_vec i p.1) (A, false) ≤ M) ∧
        (∃ i₀ : Fin m, M = ent.S (fun p : Config (Site L) q × Fin 1 => w_vec i₀ p.1) (A, false)) ∧
        ent.S (fun p : Config (Site L) q × Fin 1 => v p.1) (A, false) ≤
          2 * (m : ℝ) * (Real.log (m : ℝ) + M) := by
  sorry

theorem lem_5_10_isoperimetry (geom : Geometry) (L : ℕ) (A : Finset (Site L))
    (hHalf : 2 * A.card ≤ L * L) :
    A.card ≤ 2 * (edgeBoundaryCard geom L A) ^ 2 ∧
    (geom = .openGrid → openGridPaddingEdges L A ≤ 12 * edgeBoundaryCard .openGrid L A) := by
  sorry

theorem thm_1_3_all_states_area
    (q ρ g : ℕ) (J Δ : ℝ)
    (hq : 2 ≤ q) (hρ : 1 ≤ ρ) (hg : 1 ≤ g) (hJ : 0 < J) (hΔ : 0 < Δ)
    (ent : QuantumEntropyLaws q)
    (hAna : AllStatesAnalyticInput q ρ J Δ g ent) :
    ∃ (C w₀ : ℝ), 0 < C ∧ 0 < w₀ ∧
      ∀ (geom : Geometry) (L m : ℕ) (E₀ w : ℝ)
        (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
        (V : Matrix (Config (Site L) q) (Fin m) ℂ)
        (Ω : Config (Site L) q → ℂ) (A : Finset (Site L)),
        1 ≤ L → 1 ≤ m → m ≤ g →
        0 ≤ w → w ≤ w₀ →
        HasGappedBand H.toMatrix P E₀ w Δ m →
        RangeIsometry V P →
        vecNormSq Ω = 1 →
        P.mulVec Ω = Ω →
        ent.S (fun p : Config (Site L) q × Fin 1 => Ω p.1) (A, false) ≤
          C * (edgeBoundaryCard geom L A : ℝ) := by
  sorry

end QuantumStorageAreaLaw
