-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.Operators
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Exterior Hamiltonians for exact and approximate recovery. -/

public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

section EnergyShift

variable {α : Type*} [Fintype α] [DecidableEq α]
    {H P : Matrix α α ℂ} {E₀ e w Δ : ℝ} {D : ℕ}

omit [Fintype α] in
private theorem scalarHermitian (c : ℝ) : ((c : ℂ) • (1 : Matrix α α ℂ)).IsHermitian :=
  isHermitian_one.smul (by simp [IsSelfAdjoint])

private theorem compressShift (A : Matrix α α ℂ) (hA : A * A = A) :
    A * (H - (E₀ : ℂ) • 1) * A = A * H * A - (E₀ : ℂ) • A := by
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hA]

/-- Move the bottom of the spectral band to zero without changing its projection or gap. -/
theorem HasGappedBand.shift (h : HasGappedBand H P E₀ w Δ D) :
    HasGappedBand (H - (E₀ : ℂ) • 1) P 0 w Δ D where
  rank_pos := h.rank_pos
  h_herm := h.h_herm.sub (scalarHermitian E₀)
  p_proj := h.p_proj
  comm := by
    rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, h.comm]
  rank_eq := h.rank_eq
  band_lo := by
    rw [compressShift P h.p_proj.2, MatrixLe, Complex.ofReal_zero, zero_smul, sub_zero]
    exact h.band_lo
  band_hi := by
    rw [compressShift P h.p_proj.2, zero_add, MatrixLe, sub_sub_eq_add_sub,
      add_comm, ← add_smul, ← Complex.ofReal_add]
    exact h.band_hi
  gap_bound := by
    have hP : IsIdempotentElem P := h.p_proj.2
    rw [compressShift (1 - P) hP.one_sub.eq, zero_add, MatrixLe, ← sub_add_eq_sub_sub,
      ← add_smul, ← Complex.ofReal_add, ← add_assoc]
    exact h.gap_bound

/-- Restore a scalar energy offset without changing the ground vector or the gap. -/
theorem HasUniqueGroundState.unshift {ω : α → ℂ}
    (h : HasUniqueGroundState (H - (E₀ : ℂ) • 1) ω e Δ) :
    HasUniqueGroundState H ω (e + E₀) Δ where
  h_herm := by simpa only [sub_add_cancel] using h.h_herm.add (scalarHermitian E₀)
  unit := h.unit
  eig := by
    have he := h.eig
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at he
    rw [Complex.ofReal_add, add_smul, he]
  gap := by
    rw [add_comm e, Complex.ofReal_add, add_smul, sub_add_eq_sub_sub]
    exact h.gap

end EnergyShift

section NormBounds

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem normBound {A : Matrix α α ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hA : A.PosSemidef) (hle : MatrixLe A ((c : ℂ) • 1)) :
    OpNormLe A c := by
  rw [opNormLe_iff, l2_opNorm_toEuclideanCLM,
    CStarAlgebra.norm_le_iff_le_algebraMap A hc hA.nonneg,
    IsScalarTower.algebraMap_apply ℝ ℂ (Matrix α α ℂ), Algebra.algebraMap_eq_smul_one]
  exact hle

private theorem penaltyBound {E : Matrix α α ℂ} (hE : E.PosSemidef) (hle : MatrixLe E 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) • (1 - E)).IsHermitian ∧ OpNormLe ((t : ℂ) • (1 - E)) t := by
  have h : (1 - E).PosSemidef := hle
  have hn : ‖1 - E‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.nonneg).mpr (sub_le_self _ hE.nonneg)
  refine ⟨h.isHermitian.smul (by simp [IsSelfAdjoint]), opNormLe_iff.mpr ?_⟩
  rw [l2_opNorm_toEuclideanCLM, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_right ht hn

private theorem projectionPenalty {E : Matrix α α ℂ} (hE : IsOrthProj E)
    {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) • (1 - E)).IsHermitian ∧ OpNormLe ((t : ℂ) • (1 - E)) t := by
  have hI : IsIdempotentElem E := hE.2
  have pos {A : Matrix α α ℂ} (h : IsOrthProj A) : A.PosSemidef := by
    simpa only [h.1.eq, h.2] using posSemidef_conjTranspose_mul_self A
  exact penaltyBound (pos hE) (pos (A := 1 - E) ⟨isHermitian_one.sub hE.1, hI.one_sub.eq⟩) ht

private theorem compressedBounds {D : ℕ} {H P : Matrix α α ℂ} {V : Matrix α (Fin D) ℂ}
    {w Δ : ℝ} (hBand : HasGappedBand H P 0 w Δ D) (hIso : RangeIsometry V P) :
    (Vᴴ * H * V).PosSemidef ∧ MatrixLe (Vᴴ * H * V) ((w : ℂ) • 1) := by
  have hPV : P * V = V := by
    rw [← hIso.range_eq, Matrix.mul_assoc, hIso.iso, Matrix.mul_one]
  have hVP : Vᴴ * P = Vᴴ := by
    rw [← hIso.range_eq, ← Matrix.mul_assoc, hIso.iso, Matrix.one_mul]
  have hcomp : Vᴴ * (P * H * P) * V = Vᴴ * H * V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVP, Matrix.mul_assoc _ P V, hPV]
  have hlo := hBand.band_lo
  have hhi := hBand.band_hi
  rw [MatrixLe, Complex.ofReal_zero, zero_smul, sub_zero] at hlo
  rw [MatrixLe, zero_add] at hhi
  constructor
  · rw [← hcomp]
    exact hlo.conjTranspose_mul_mul_same V
  · have h := hhi.conjTranspose_mul_mul_same V
    rw [Matrix.mul_sub, Matrix.sub_mul, hcomp, Matrix.mul_smul, hVP, Matrix.smul_mul,
      hIso.iso] at h
    exact h

/-- Tensoring the transposed band Hamiltonian with an identity costs at most the band width. -/
private theorem referenceBound (β : Type*) [Fintype β] [DecidableEq β]
    {D : ℕ} {H P : Matrix α α ℂ} {V : Matrix α (Fin D) ℂ}
    {w Δ : ℝ} (hBand : HasGappedBand H P 0 w Δ D) (hIso : RangeIsometry V P)
    (hw : 0 ≤ w) :
    let B := (1 : Matrix β β ℂ) ⊗ₖ (Vᴴ * H * V)ᵀ
    B.IsHermitian ∧ OpNormLe B w := by
  obtain ⟨hlo, hhi⟩ := compressedBounds hBand hIso
  have h1 : (1 : Matrix β β ℂ).PosSemidef := .one
  have hB := h1.kronecker hlo.transpose
  refine ⟨hB.isHermitian, normBound hw hB ?_⟩
  rw [MatrixLe] at hhi
  have h := h1.kronecker hhi.transpose
  have hsub (A B : Matrix (Fin D) (Fin D) ℂ) :
      (1 : Matrix β β ℂ) ⊗ₖ (A - B) = (1 : Matrix β β ℂ) ⊗ₖ A - (1 : Matrix β β ℂ) ⊗ₖ B := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [kronecker_apply, Matrix.sub_apply, mul_sub]
  rw [transpose_sub, transpose_smul, transpose_one, hsub, kronecker_smul, one_kronecker_one] at h
  exact h

private theorem combinedNorm {A B : Matrix α α ℂ} {w W Δ : ℝ}
    (hA : OpNormLe A (W + Δ)) (hB : OpNormLe B w) (hwW : w ≤ W) :
    OpNormLe (A - B) (2 * W + Δ) := by
  rw [opNormLe_iff, l2_opNorm_toEuclideanCLM] at hA hB ⊢
  rw [two_mul, add_right_comm]
  exact (norm_sub_le A B).trans (add_le_add hA (hB.trans hwW))

end NormBounds

section Exterior

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q D : ℕ} (Q : Finset Λ)

private theorem embedReference (B : Matrix (Fin D) (Fin D) ℂ) :
    embedExtOp Q ((1 : SpinOp {z : Λ // z ∉ Q} q) ⊗ₖ B) =
      (1 : SpinOp Λ q) ⊗ₖ B := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [embedExtOp, of_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : ∀ z ∈ Q, x z = y z
  · have he : (fun z : {z : Λ // z ∉ Q} => x z.1) = (fun z => y z.1) ↔ x = y := by
      refine ⟨fun e => funext fun z => ?_, fun e => by rw [e]⟩
      by_cases hz : z ∈ Q
      · exact h z hz
      · exact congrFun e ⟨z, hz⟩
    simp only [ite_eq_left h, he]
  · have hne : x ≠ y := fun e => h (fun z _ => congrFun e z)
    rw [ite_eq_right h, ite_eq_right hne, zero_mul]

private theorem embedIdentity :
    embedExtOp Q (1 : Matrix (Config {z : Λ // z ∉ Q} q × Fin D)
      (Config {z : Λ // z ∉ Q} q × Fin D) ℂ) = 1 := by
  simpa only [one_kronecker_one] using
    embedReference (q := q) Q (1 : Matrix (Fin D) (Fin D) ℂ)

variable (A B : Matrix (Config {z : Λ // z ∉ Q} q × Fin D)
    (Config {z : Λ // z ∉ Q} q × Fin D) ℂ)

private theorem embedSub :
    embedExtOp Q (A - B) = embedExtOp Q A - embedExtOp Q B := by
  ext i j
  simp only [embedExtOp, Matrix.sub_apply, of_apply]
  split <;> simp

private theorem embedPenalty (t : ℝ) :
    embedExtOp Q ((t : ℂ) • (1 - A)) = (t : ℂ) • (1 - embedExtOp Q A) := by
  rw [← embedIdentity Q, ← embedSub]
  ext i j
  simp only [embedExtOp, Matrix.smul_apply, of_apply]
  split <;> simp

/-- A fixed configuration on the erased region selects a principal submatrix equal to A. -/
private theorem exteriorPositive (hq : 1 ≤ q) (h : (embedExtOp Q A).PosSemidef) :
    A.PosSemidef := by
  let c : Config Q q := fun _ => ⟨0, hq⟩
  let f : Config {z : Λ // z ∉ Q} q × Fin D → Config Λ q × Fin D :=
    fun p => (mergeCfg Q c p.1, p.2)
  have hsub : (embedExtOp Q A).submatrix f f = A := by
    ext ⟨x,i⟩ ⟨y,j⟩
    have hin : ∀ z ∈ Q, mergeCfg Q c x z = mergeCfg Q c y z := by
      intro z hz
      simp only [mergeCfg, dite_eq_left hz]
    have hout (a : Config {z : Λ // z ∉ Q} q) :
        (fun z : {z : Λ // z ∉ Q} => mergeCfg Q c a z.1) = a := by
      funext z
      simp only [mergeCfg, dite_eq_right z.2]
    simp only [submatrix_apply, f, embedExtOp, of_apply, ite_eq_left hin, hout]
  exact hsub ▸ h.submatrix f

private theorem exteriorPenalty (hq : 1 ≤ q) (h : (embedExtOp Q A).PosSemidef)
    (hle : MatrixLe (embedExtOp Q A) 1) {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) • (1 - A)).IsHermitian ∧ OpNormLe ((t : ℂ) • (1 - A)) t := by
  refine penaltyBound (exteriorPositive Q A hq h) (exteriorPositive Q (1 - A) hq ?_) ht
  rw [embedSub, embedIdentity]
  exact hle

end Exterior

private theorem restorePin {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {H : Matrix α α ℂ} {K : Matrix (α × Fin D) (α × Fin D) ℂ}
    {ω : α × Fin D → ℂ} {E₀ e Δ : ℝ}
    (h : HasUniqueGroundState
      ((H - (E₀ : ℂ) • 1) ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + K) ω e Δ) :
    HasUniqueGroundState (H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + K) ω (e + E₀) Δ := by
  have hsub (A B : Matrix α α ℂ) (C : Matrix (Fin D) (Fin D) ℂ) :
      (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [kronecker_apply, Matrix.sub_apply, sub_mul]
  rw [hsub, smul_kronecker, one_kronecker_one, sub_add_eq_add_sub] at h
  exact h.unshift

/-- For a flat band, an exterior penalty pins the purification at the original gap. -/
abbrev ExactPinLemma : Prop := ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (_hD : 1 ≤ D) (H P : SpinOp Λ q) (Δ : ℝ)
    (V : Matrix (Config Λ q) (Fin D) ℂ) (Q : Finset Λ)
    (_hBand : HasGappedBand H P 0 0 Δ D)
    (_hΔ : 0 < Δ)
    (_hIso : RangeIsometry V P)
    (_hCorr : IsCorrectable P Q),
    ∃ E : Matrix (Config {z : Λ // z ∉ Q} q × Fin D)
                 (Config {z : Λ // z ∉ Q} q × Fin D) ℂ,
      let E_full := embedExtOp Q E
      let PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
      let Ψ := purifiedState V
      IsOrthProj E ∧
      E_full * PF = PF * E_full ∧
      PF * E_full * PF = ketBra Ψ Ψ ∧
      HasUniqueGroundState (H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + (Δ : ℂ) • (1 - E_full)) Ψ 0 Δ

theorem exact_pin_assembly (pin : ExactPinLemma)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q D : ℕ} {E₀ Δ : ℝ}
    (_hq : 1 ≤ q) (hD : 1 ≤ D) (H P : SpinOp Λ q)
    (V : Matrix (Config Λ q) (Fin D) ℂ) (Q : Finset Λ)
    (hBand : HasGappedBand H P E₀ 0 Δ D) (hIso : RangeIsometry V P)
    (hΔ : 0 < Δ) (hCorr : IsCorrectable P Q) :
    ∃ K : Matrix (Config {z : Λ // z ∉ Q} q × Fin D)
                 (Config {z : Λ // z ∉ Q} q × Fin D) ℂ,
      K.IsHermitian ∧ OpNormLe K Δ ∧
      ∃ e : ℝ, HasUniqueGroundState (H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + embedExtOp Q K)
        (purifiedState V) e Δ := by
  obtain ⟨E, hE, _, _, hgs⟩ :=
    pin hD _ P Δ V Q hBand.shift hΔ hIso hCorr
  obtain ⟨hK, hn⟩ := projectionPenalty hE hΔ.le
  refine ⟨(Δ : ℂ) • (1 - E), hK, hn, 0 + E₀, ?_⟩
  rw [embedPenalty]
  exact restorePin hgs

/-- Subtract the reference Hamiltonian on the exterior, preserving the spectral
and trace distance bounds for the approximately pinned state. -/
abbrev DecoderPinLemma : Prop := ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (_hD : 1 ≤ D) (P : SpinOp Λ q) (V : Matrix (Config Λ q) (Fin D) ℂ)
    (Q : Finset Λ) (dec : CPTPMap (Config {z : Λ // z ∉ Q} q) (Fin D)) (ε : ℝ)
    (_hIso : RangeIsometry V P)
    (_hFid : 1 - ε ≤ entFidelity V Q dec),
    let E := approxPinOp Q dec
    let Ψ := purifiedState V
    let PF := P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
    E.PosSemidef ∧
    MatrixLe E 1 ∧
    (vecInner Ψ (E.mulVec Ψ)).re = entFidelity V Q dec ∧
    1 - ε ≤ (vecInner Ψ (E.mulVec Ψ)).re ∧
    ∀ a : Config Λ q × Fin D → ℂ,
      PF.mulVec a = a → vecInner Ψ a = 0 →
      (vecInner a (E.mulVec a)).re ≤ ε * vecNormSq a

abbrev SpectralPinLemma : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α] {D : ℕ}
    (_hD : 1 ≤ D) (H P : Matrix α α ℂ) (V : Matrix α (Fin D) ℂ)
    (E : Matrix (α × Fin D) (α × Fin D) ℂ)
    (w W Δ ε : ℝ)
    (_hBand : HasGappedBand H P 0 w Δ D)
    (_hIso : RangeIsometry V P)
    (_hw : 0 ≤ w) (_hwW : w ≤ W) (_hΔ : 0 < Δ)
    (_hε : 0 ≤ ε)
    (_hSmall : (W + Δ) * Real.sqrt ε ≤ Δ / 8)
    (_hE_psd : E.PosSemidef)
    (_hE_le : MatrixLe E 1)
    (_hE_psi : 1 - ε ≤ (vecInner (purifiedState V) (E.mulVec (purifiedState V))).re)
    (_hE_orth : ∀ a : α × Fin D → ℂ,
      (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)).mulVec a = a →
      vecInner (purifiedState V) a = 0 →
      (vecInner a (E.mulVec a)).re ≤ ε * vecNormSq a),
    let h := Vᴴ * H * V
    let t := W + Δ
    let G := H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) -
             (1 : Matrix α α ℂ) ⊗ₖ h.transpose + (t : ℂ) • (1 - E)
    ∃ (u : α × Fin D → ℂ) (lam0 : ℝ),
      HasUniqueGroundState G u lam0 (Δ / 2) ∧
      pureTraceDist u (purifiedState V) ≤ 4 * t * Real.sqrt ε / Δ

theorem approx_pin_assembly (decoder : DecoderPinLemma) (spectral : SpectralPinLemma)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q D : ℕ} {E₀ w W Δ ε : ℝ}
    (hq : 1 ≤ q) (hD : 1 ≤ D) (H P : SpinOp Λ q)
    (V : Matrix (Config Λ q) (Fin D) ℂ) (Q : Finset Λ)
    (hBand : HasGappedBand H P E₀ w Δ D) (hIso : RangeIsometry V P)
    (hΔ : 0 < Δ) (hw : 0 ≤ w) (hwW : w ≤ W) (hε : 0 ≤ ε)
    (hSmall : (W + Δ) * Real.sqrt ε ≤ Δ / 8)
    (hDec : ∃ dec : CPTPMap (Config {z : Λ // z ∉ Q} q) (Fin D),
      1 - ε ≤ entFidelity V Q dec) :
    ∃ K : Matrix (Config {z : Λ // z ∉ Q} q × Fin D)
                 (Config {z : Λ // z ∉ Q} q × Fin D) ℂ,
      K.IsHermitian ∧ OpNormLe K (2 * W + Δ) ∧
      ∃ (u : Config Λ q × Fin D → ℂ) (e : ℝ),
        HasUniqueGroundState (H ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + embedExtOp Q K)
          u e (Δ / 2) ∧
        pureTraceDist u (purifiedState V) ≤ 4 * (W + Δ) * Real.sqrt ε / Δ := by
  obtain ⟨dec, hFid⟩ := hDec
  obtain ⟨hpos, hle, _, hpsi, horth⟩ :=
    decoder hD P V Q dec ε hIso hFid
  obtain ⟨u, e, hgs, hdist⟩ :=
    spectral hD _ P V (approxPinOp Q dec) w W Δ ε
      hBand.shift hIso hw hwW hΔ hε hSmall hpos hle hpsi horth
  let A := dec.dualTensorId (ketBra (maxEntangled D) (maxEntangled D))
  let R := (Vᴴ * (H - (E₀ : ℂ) • 1) * V)ᵀ
  obtain ⟨hA, hnA⟩ := exteriorPenalty Q A hq hpos hle (add_nonneg (hw.trans hwW) hΔ.le)
  obtain ⟨hB, hnB⟩ := referenceBound (Config {z : Λ // z ∉ Q} q) hBand.shift hIso hw
  refine ⟨((W + Δ : ℝ) : ℂ) • (1 - A) - (1 : SpinOp {z : Λ // z ∉ Q} q) ⊗ₖ R,
    hA.sub hB, combinedNorm hnA hnB hwW, u, e + E₀, ?_, hdist⟩
  apply restorePin
  rw [embedSub, embedPenalty, embedReference, ← add_sub_assoc, ← sub_add_eq_add_sub]
  exact hgs

end QuantumStorageAreaLaw
