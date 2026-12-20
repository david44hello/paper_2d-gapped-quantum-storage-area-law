-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy
import QuantumStorageAreaLaw.Proofs.Operators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stability of a finite orthonormal frame and the entropy of a vector in its span. -/

public section
namespace QuantumStorageAreaLaw
open Matrix WithLp
open scoped ComplexOrder InnerProductSpace

namespace Frames

variable {α : Type*} [Fintype α] {m : ℕ}

theorem energy (x : α → ℂ) : star x ⬝ᵥ x = (vecNormSq x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.star_def, Complex.conj_mul']

theorem gram {β : Type*} [Fintype β] (V : Matrix α β ℂ) (x : α → ℂ) :
    star x ⬝ᵥ ((V * Vᴴ) *ᵥ x) = (vecNormSq (Vᴴ *ᵥ x) : ℂ) := by
  rw [← energy, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    mulVec_mulVec]

theorem frame_quad (A : Matrix α (Fin m) ℂ) (x : α → ℂ) :
    star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) =
      ((∑ i : Fin m, ‖star (fun k => A k i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram]
  rfl

omit [Fintype α] in
theorem columnsSum (A : Matrix α (Fin m) ℂ) :
    ∑ i, ketBra (fun k => A k i) (fun k => A k i) = A * Aᴴ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, ketBra]

theorem rankOneQuad (v x : α → ℂ) :
    star x ⬝ᵥ (ketBra v v *ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  let A : Matrix α (Fin 1) ℂ := Matrix.of (fun k _ => v k)
  simpa [← columnsSum, A, Fin.sum_univ_one] using frame_quad A x

theorem projected [DecidableEq α] {P : Matrix α α ℂ} (hp : IsOrthProj P) (w x : α → ℂ)
    (hw : P *ᵥ w = w) : star w ⬝ᵥ x = star w ⬝ᵥ P *ᵥ x := by
  conv_lhs => rw [← hw, star_mulVec, hp.1.eq, ← dotProduct_mulVec]

theorem overlapBound (v x : α → ℂ) :
    ‖star v ⬝ᵥ x‖ ^ 2 ≤ vecNormSq v * vecNormSq x := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 v) (toLp 2 x)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  rw [vecNormSq_toLp, vecNormSq_toLp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

variable [DecidableEq α]

theorem isoProj {P : Matrix α α ℂ} {V : Matrix α (Fin m) ℂ}
    (h : RangeIsometry V P) : IsOrthProj P := by
  rw [← h.range_eq]
  refine ⟨isHermitian_mul_conjTranspose_self _, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, h.iso, Matrix.one_mul]

theorem isoCol {P : Matrix α α ℂ} {V : Matrix α (Fin m) ℂ}
    (h : RangeIsometry V P) (i : Fin m) :
    P *ᵥ (fun k => V k i) = (fun k => V k i) := by
  have hv : P * V = V := by rw [← h.range_eq, Matrix.mul_assoc, h.iso, Matrix.mul_one]
  exact funext fun k => congrArg (fun M => M k i) hv

theorem parseval {P : Matrix α α ℂ} {V : Matrix α (Fin m) ℂ}
    (h : RangeIsometry V P) (x : α → ℂ) :
    ∑ i : Fin m, ‖star (fun k => V k i) ⬝ᵥ x‖ ^ 2 = vecNormSq (P *ᵥ x) := by
  apply Complex.ofReal_injective
  have hp := isoProj h
  rw [← frame_quad, h.range_eq]
  simpa only [hp.1.eq, hp.2] using gram P x

theorem oneTerm (a b : ℂ) :
    3 / 4 * ‖a‖ ^ 2 - 3 * ‖b - a‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  have ht := norm_sub_le b (b - a)
  rw [sub_sub_cancel] at ht
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖b‖ - 3 * ‖b - a‖)]

/-- Coordinatewise Cauchy--Schwarz on the projected test vector. -/
theorem lower {P : Matrix α α ℂ} {V W : Matrix α (Fin m) ℂ}
    (hm : 1 ≤ m) (h : RangeIsometry V P)
    (hw : ∀ i, P *ᵥ (fun k => W k i) = (fun k => W k i))
    (hclose : ∀ i, vecNorm ((fun k => W k i) - (fun k => V k i)) ≤
      1 / (4 * Real.sqrt (m : ℝ))) (x : α → ℂ) :
    9 / 16 * vecNormSq (P *ᵥ x) ≤ ∑ i : Fin m, ‖star (fun k => W k i) ⬝ᵥ x‖ ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let r := (1 / (4 * Real.sqrt (m : ℝ))) ^ 2
  have hr : (m : ℝ) * r = 1 / 16 := by
    unfold r
    rw [div_pow, mul_pow, Real.sq_sqrt hm'.le]
    field_simp
    ring
  have step (i : Fin m) :
      3 / 4 * ‖star (fun k => V k i) ⬝ᵥ x‖ ^ 2 - 3 * (r * vecNormSq (P *ᵥ x)) ≤
        ‖star (fun k => W k i) ⬝ᵥ x‖ ^ 2 := by
    let d := (fun k => W k i) - (fun k => V k i)
    have hfix : P *ᵥ d = d := by unfold d; rw [mulVec_sub, hw, isoCol h]
    have hsq : vecNormSq d ≤ r := by
      have he := pow_le_pow_left₀ (show 0 ≤ vecNorm d from Real.sqrt_nonneg _) (hclose i) 2
      rw [vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)] at he
      exact he
    have herr := (overlapBound d (P *ᵥ x)).trans
      (mul_le_mul_of_nonneg_right hsq (by unfold vecNormSq; positivity))
    rw [← projected (isoProj h) d x hfix] at herr
    unfold d at herr
    rw [star_sub, sub_dotProduct] at herr
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left herr (by norm_num : (0:ℝ) ≤ 3)) _)
      (oneTerm _ _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, parseval h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith only [hs, congrArg (fun z => z * vecNormSq (P *ᵥ x)) hr]

theorem projectionQuad {P : Matrix α α ℂ} (hp : IsOrthProj P) (x : α → ℂ) :
    star x ⬝ᵥ P *ᵥ x = (vecNormSq (P *ᵥ x) : ℂ) := by
  simpa only [hp.1.eq, hp.2] using gram P x

theorem dualFrame {P : Matrix α α ℂ} {V W : Matrix α (Fin m) ℂ}
    (hm : 1 ≤ m) (h : RangeIsometry V P)
    (hw : ∀ i, P *ᵥ (fun k => W k i) = (fun k => W k i))
    (hclose : ∀ i, vecNorm ((fun k => W k i) - (fun k => V k i)) ≤
      1 / (4 * Real.sqrt (m : ℝ))) :
    MatrixLe (((9 / 16 : ℝ) : ℂ) • P) (W * Wᴴ) ∧
    ∀ v, vecNormSq v = 1 → P *ᵥ v = v →
      MatrixLe (((1 / (2 * (m : ℝ)) : ℝ) : ℂ) • ketBra v v)
        (((m : ℂ)⁻¹) • (W * Wᴴ)) := by
  have hp := isoProj h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlin := lower (W := W) hm h hw hclose
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (isHermitian_mul_conjTranspose_self W).sub (hp.1.smul (by simp [IsSelfAdjoint]))
    intro x
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, frame_quad,
      projectionQuad hp, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, eq_self_iff_true, and_true, sub_nonneg]
    exact hlin x
  intro v hv hvp
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · have hk : (ketBra v v).IsHermitian := by
      ext a b
      simp [ketBra, mul_comm]
    exact ((isHermitian_mul_conjTranspose_self W).smul (by simp [IsSelfAdjoint])).sub
      (hk.smul (by simp [IsSelfAdjoint]))
  intro x
  have hvx := overlapBound v (P *ᵥ x)
  rw [hv, one_mul, ← projected hp v x hvp] at hvx
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, smul_mulVec, dotProduct_smul,
    dotProduct_smul, rankOneQuad, frame_quad, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im,
    eq_self_iff_true, and_true, sub_nonneg]
  field_simp
  nlinarith only [hvx, sq_nonneg ‖star v ⬝ᵥ x‖, hlin x]

end Frames

theorem lem_5_8_frame_proof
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
  let W := Matrix.of fun k i => w_vec i k
  have hs := Frames.dualFrame (W := W) hm hIso hw_in hw_close
  rw [← Frames.columnsSum] at hs
  refine ⟨hs.1, ?_⟩
  intro v A hv hvp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let f := fun i => ent.S (fun p : Config (Site L) q × Fin 1 => w_vec i p.1) (A, false)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨f j, fun i => hj i (Finset.mem_univ _), ⟨j, rfl⟩, ?_⟩
  have hsum : (∑ i, f i) ≤ (m : ℝ) * f j := by
    simpa using Finset.sum_le_card_nsmul Finset.univ f (f j) hj
  have hmean : (m : ℝ)⁻¹ * ∑ i, f i ≤ f j :=
    (inv_mul_le_iff₀ hm').mpr hsum
  have hc := ent.frame_concavity hm (1 / (2 * m)) (by positivity) v w_vec A hv hw_unit
    (hs.2 v hv hvp)
  rw [one_div, inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2 * m)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hmean _) (by positivity))

end QuantumStorageAreaLaw
