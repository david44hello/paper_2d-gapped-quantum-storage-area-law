-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.PowersStormer
import QuantumStorageAreaLaw.Proofs.Matricize
import QuantumStorageAreaLaw.Proofs.PinControl
import QuantumStorageAreaLaw.Proofs.Frame
import QuantumStorageAreaLaw.Proofs.GramTest
import QuantumStorageAreaLaw.Proofs.PolarFamily
import QuantumStorageAreaLaw.Proofs.BandCompression
import Mathlib.Tactic.Linarith

/-! Exterior projection from polar factors and a binary test. The second
operator is the sum over the other columns, so no division by m-1 occurs. -/

public section
namespace QuantumStorageAreaLaw
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

private theorem distinguish {α β ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype ι] (A : Matrix α β ℂ)
    (B : ι → Matrix α β ℂ) {ξ : ℝ}
    (htest : ∀ i (R : Matrix β β ℂ), ‖R‖ ≤ 1 → ‖trace (Aᴴ * B i * R)‖ ≤ ξ)
    (hA : (trace (A*Aᴴ)).re = 1) :
    ∃ E : Matrix α α ℂ, IsOrthProj E ∧
      1 - Fintype.card ι * ξ ≤ (trace (E * (A*Aᴴ))).re ∧
      ∀ j, (trace (E * (B j * (B j)ᴴ))).re ≤ Fintype.card ι * ξ := by
  obtain ⟨S, W, hs, hS, hw, hs'⟩ := polarFamily (fun _ : Fin 1 => A)
  obtain ⟨T, Y, ht, hT, hy, ht'⟩ := polarFamily B
  rw [Fin.sum_univ_one] at hS hs'
  exact gram_test A B hs hS hs' ht hT ht' (hw 0) hy htest hA

theorem lem_5_5_pins_all_proof :
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (S₁ S₂ : Matrix α α ℂ)
      (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef),
      frobNormSq (S₁ - S₂) ≤
        hermTraceNorm (posSemidef_sq_sub_isHermitian h₁ h₂)) ∧
    (∀ {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q m : ℕ}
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
          OpNormLe (P * E * P - ketBra (v i) (v i)) ((m : ℝ) * Real.sqrt κ)) := by
  refine ⟨fun X Y hx hy => powersStormer X Y hx hy, ?_⟩
  intro Λ _ _ q m hm P V Z η hη hV ho κ i
  let v := fun j x => V x j
  let J := {j : Fin m // j ≠ i}
  let A := matricize Z (v i)
  let B := fun j : J => matricize Z (v j.val)
  have hunit : vecNormSq (v i) = 1 := by
    apply Complex.ofReal_injective
    have he := congrArg (fun M => M i i) hV.iso
    simp only [Matrix.one_apply_eq] at he
    rw [← Frames.energy, Complex.ofReal_one]
    exact he
  have hA : (trace (A * Aᴴ)).re = 1 := (trace_matricize_mul_conjTranspose_re Z (v i)).trans hunit
  obtain ⟨E, he, hi, hj⟩ := distinguish A B (ξ := 2 * η) (fun j =>
    norm_trace_matricize_le Z (v i) (v j.val) hη
      (fun O hh hn => ho O hh hn i j.val (Ne.symm j.property))) hA
  have hκ : (Fintype.card J:ℝ) * (2 * η) ≤ κ := by
    have hcard : Fintype.card J ≤ m :=
      (Fintype.card_le_of_injective (fun j : J => j.val) Subtype.val_injective).trans_eq
        (Fintype.card_fin _)
    have hle : (Fintype.card J:ℝ) ≤ (m:ℝ)^2 := by
      exact_mod_cast hcard.trans (show m ≤ m^2 by nlinarith)
    unfold κ
    linarith only [mul_le_mul_of_nonneg_right hle hη]
  let M := embedComplOp Z E
  have hp : 1 - κ ≤ (vecInner (v i) (M *ᵥ v i)).re := by
    rw [show M = embedComplOp Z E from rfl, vecInner_embedComplOp_eq_trace]
    exact (sub_le_sub_left hκ 1).trans hi
  have hn : ∀ j, j ≠ i → (vecInner (v j) (M *ᵥ v j)).re ≤ κ := by
    intro j hji
    rw [show M = embedComplOp Z E from rfl, vecInner_embedComplOp_eq_trace]
    exact (hj ⟨j, hji⟩).trans hκ
  exact ⟨E, he, hp, hn, pinControl P M V i (by unfold κ; positivity)
    hV (embedComplOp_isOrthProj Z he) hp hn⟩

end QuantumStorageAreaLaw
