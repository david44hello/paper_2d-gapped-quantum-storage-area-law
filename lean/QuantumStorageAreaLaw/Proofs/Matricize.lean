-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QuantumStorageAreaLaw.Proofs.Operators

/-! Matrix representations of states across a region and its complement. -/

public section
namespace QuantumStorageAreaLaw

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ} (Z : Finset Λ)

/-- Arrange the amplitudes with exterior configurations as rows and local ones as columns. -/
@[expose] def matricize (v : Config Λ q → ℂ) :
    Matrix (Config {x : Λ // x ∉ Z} q) (Config Z q) ℂ :=
  Matrix.of fun e z => v (mergeCfg Z z e)

private def splitConfig (q : ℕ) :
    Config Λ q ≃ Config Z q × Config {x : Λ // x ∉ Z} q :=
  Equiv.piEquivPiSubtypeProd (fun x => x ∈ Z) (fun _ => Fin q)

private theorem vecInner_matricize (v w : Config Λ q → ℂ) :
    vecInner v w = Matrix.trace ((matricize Z v)ᴴ * matricize Z w) := by
  unfold vecInner
  rw [← (splitConfig Z q).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private theorem matricize_embedComplOp (v : Config Λ q → ℂ)
    (E : SpinOp {x : Λ // x ∉ Z} q) :
    matricize Z ((embedComplOp Z E).mulVec v) = E * matricize Z v := by
  have h (x y : Config Λ q) : embedComplOp Z E x y =
      if (splitConfig Z q x).1 = (splitConfig Z q y).1 then
        E (splitConfig Z q x).2 (splitConfig Z q y).2 else 0 := by
    have hxy : (∀ z ∈ Z, x z = y z) ↔ (splitConfig Z q x).1 = (splitConfig Z q y).1 :=
      ⟨fun h => funext fun z => h z z.2, fun h z hz => congrFun h ⟨z, hz⟩⟩
    simp only [embedComplOp, of_apply, hxy]
    rfl
  ext e z
  change ((embedComplOp Z E) *ᵥ v) ((splitConfig Z q).symm (z, e)) = _
  rw [mulVec, dotProduct, ← (splitConfig Z q).symm.sum_comp, Fintype.sum_prod_type_right]
  simp [h, ite_mul, Matrix.mul_apply]
  rfl

private theorem matricize_embedOp (w : Config Λ q → ℂ) (O : SpinOp Z q) :
    matricize Z ((embedOp Z O).mulVec w) = matricize Z w * Oᵀ := by
  have h (x y : Config Λ q) : embedOp Z O x y =
      if (splitConfig Z q x).2 = (splitConfig Z q y).2 then
        O (splitConfig Z q x).1 (splitConfig Z q y).1 else 0 := by
    have hxy : (∀ z, z ∉ Z → x z = y z) ↔ (splitConfig Z q x).2 = (splitConfig Z q y).2 :=
      ⟨fun h => funext fun z => h z z.2, fun h z hz => congrFun h ⟨z, hz⟩⟩
    simp only [embedOp, of_apply, hxy]
    rfl
  ext e z
  change ((embedOp Z O) *ᵥ w) ((splitConfig Z q).symm (z, e)) = _
  rw [mulVec, dotProduct, ← (splitConfig Z q).symm.sum_comp, Fintype.sum_prod_type]
  simp [h, ite_mul, Matrix.mul_apply, mul_comm]
  rfl

/-- An exterior expectation is the trace pairing against the reduced state. -/
theorem vecInner_embedComplOp_eq_trace (v : Config Λ q → ℂ)
    (E : SpinOp {x : Λ // x ∉ Z} q) :
    vecInner v ((embedComplOp Z E).mulVec v) =
      Matrix.trace (E * (matricize Z v * (matricize Z v)ᴴ)) := by
  rw [vecInner_matricize Z, matricize_embedComplOp, trace_mul_comm, Matrix.mul_assoc]

/-- The trace of the exterior reduced state is the squared norm of the state vector. -/
theorem trace_matricize_mul_conjTranspose_re (v : Config Λ q → ℂ) :
    (Matrix.trace (matricize Z v * (matricize Z v)ᴴ)).re = vecNormSq v := by
  rw [trace_mul_comm, ← vecInner_matricize]
  simp only [vecInner, vecNormSq, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Local matrix elements pair the cross term with the transpose of the observable. -/
theorem vecInner_embedOp_eq_trace (v w : Config Λ q → ℂ) (O : SpinOp Z q) :
    vecInner v ((embedOp Z O).mulVec w) =
      Matrix.trace ((matricize Z v)ᴴ * matricize Z w * Oᵀ) := by
  rw [vecInner_matricize Z, matricize_embedOp, Matrix.mul_assoc]

private theorem transpose_contraction {α : Type*} [Fintype α] [DecidableEq α]
    {R : Matrix α α ℂ} (hR : ‖R‖ ≤ 1) : ‖Rᵀ‖ ≤ 1 := by
  have h : OpNormLe Rᴴ 1 := by
    rw [opNormLe_iff, l2_opNorm_toEuclideanCLM, l2_opNorm_conjTranspose]
    exact hR
  have hs (x : α → ℂ) : vecNormSq (star x) = vecNormSq x := by
    simp [vecNormSq]
  rw [← l2_opNorm_toEuclideanCLM, ← opNormLe_iff]
  refine ⟨zero_le_one, fun x => ?_⟩
  simpa only [mulVec_conjTranspose, star_star, hs, mulVec_transpose] using h.2 (star x)

/-- A bound on all Hermitian local contractions gives twice the bound for arbitrary
contractions by applying it to the real and imaginary parts of the transpose. -/
theorem norm_trace_matricize_le (v w : Config Λ q → ℂ) {η : ℝ} (_hη : 0 ≤ η)
    (hO : ∀ O : SpinOp Z q, O.IsHermitian → OpNormLe O 1 →
      ‖vecInner v ((embedOp Z O).mulVec w)‖ ≤ η) :
    ∀ R : SpinOp Z q, ‖R‖ ≤ 1 →
      ‖Matrix.trace ((matricize Z v)ᴴ * matricize Z w * R)‖ ≤ 2 * η := by
  intro R hR
  have bound (T : selfAdjoint (SpinOp Z q)) (hT : ‖T‖ ≤ 1) :
      ‖Matrix.trace ((matricize Z v)ᴴ * matricize Z w * (T : SpinOp Z q)ᵀ)‖ ≤ η := by
    rw [← vecInner_embedOp_eq_trace]
    exact hO T T.property (opNormLe_iff.mpr hT)
  have ht := transpose_contraction hR
  have hr := bound (realPart Rᵀ) ((realPart.norm_le Rᵀ).trans ht)
  have hi := bound (imaginaryPart Rᵀ) ((imaginaryPart.norm_le Rᵀ).trans ht)
  have hR' : R = (realPart Rᵀ : SpinOp Z q)ᵀ +
      Complex.I • (imaginaryPart Rᵀ : SpinOp Z q)ᵀ := by
    rw [← transpose_smul, ← transpose_add, realPart_add_I_smul_imaginaryPart, transpose_transpose]
  rw [hR', Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, two_mul]
  refine (norm_add_le _ _).trans (add_le_add hr ?_)
  rw [norm_smul, Complex.norm_I, one_mul]
  exact hi

end QuantumStorageAreaLaw
