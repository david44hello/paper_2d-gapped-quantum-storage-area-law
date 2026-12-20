-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy

/-! Spectral and geometric inputs in the local-to-global area estimate. -/

@[expose] public section
namespace QuantumStorageAreaLaw
open Matrix
open scoped ComplexOrder

abbrev ExteriorPinLemma : Prop := (∀ {α : Type} [Fintype α] [DecidableEq α] (S₁ S₂ : Matrix α α ℂ)
      (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef),
      frobNormSq (S₁ - S₂) ≤
        hermTraceNorm (posSemidef_sq_sub_isHermitian h₁ h₂)) ∧
    (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q m : ℕ}
      (_hm : 1 ≤ m) (P : SpinOp Λ q) (V : Matrix (Config Λ q) (Fin m) ℂ)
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
          OpNormLe (P * E * P - ketBra (v i) (v i)) ((m : ℝ) * Real.sqrt κ))

abbrev PinnedSpectrumLemma : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}
    (_hm : 1 ≤ m) (H P E_i : Matrix α α ℂ) (v_i : α → ℂ)
    (w Δ τ₀ κ θ : ℝ)
    (_hBand : HasGappedBand H P 0 w Δ m)
    (_hE_proj : IsOrthProj E_i)
    (_hv_unit : vecNormSq v_i = 1)
    (_hv_in : P.mulVec v_i = v_i)
    (_hΔ : 0 < Δ) (_hτ0 : 0 < τ₀) (_hτ1 : τ₀ ≤ 1 / 4)
    (_hκ : 0 ≤ κ) (_hθ : 0 ≤ θ)
    (_hSmall : κ + 2 * θ ≤ 1 / 4)
    (_hw0 : 0 ≤ w) (_hw : w ≤ (τ₀ * Δ) / 4)
    (_hExp : 1 - κ ≤ (vecInner v_i (E_i.mulVec v_i)).re)
    (_hComp : OpNormLe (P * E_i * P - ketBra v_i v_i) θ),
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
        (w + (3 / 4 : ℝ) * Δ) * vecNormSq x ≤ (vecInner x (Hlam.mulVec x)).re))

def GoodSquares {q ρ g : ℕ} {J Δ : ℝ} {ent : QuantumEntropyLaws q}
    (ana : AllStatesAnalyticInput q ρ J Δ g ent) (τ δ w₀ C : ℝ) : Prop :=
  ∀ {geom : Geometry} {L m s : ℕ} {E₀ w : ℝ}
    (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
    (V : Matrix (Config (Site L) q) (Fin m) ℂ)
    (Ω : Config (Site L) q → ℂ) (B Z : Finset (Site L)) (center : Site L),
    1 ≤ L → 1 ≤ m → m ≤ g → 0 ≤ w → w ≤ w₀ →
    HasGappedBand H.toMatrix P E₀ w Δ m → RangeIsometry V P →
    vecNormSq Ω = 1 → P.mulVec Ω = Ω →
    ana.sMin τ ≤ s → 4 * ana.cPatch τ * s + 4 < L →
    IsRectBounded geom L (2 * s) B → B.card ≤ 4 * s^2 →
    (∀ x ∈ B, distInf geom L x center ≤ s) →
    supBall geom L center (2 * ana.cPatch τ * s) ⊆ Z →
    (∀ x ∈ B, ∀ y, y ∉ Z → 20 * s ≤ distL1 geom L x y) →
    IsDeltaCommuting P Z δ →
    ∀ A : Finset (Site L), A ⊆ B →
      ent.S (fun p : Config (Site L) q × Fin 1 => Ω p.1) (A,false) ≤
        C * (ambBoundaryCard geom L A : ℝ)

end QuantumStorageAreaLaw
