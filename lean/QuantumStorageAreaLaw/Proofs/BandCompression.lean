-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin
import QuantumStorageAreaLaw.Proofs.Operators
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! Local observables and their compressions to an orthonormal basis of a band. -/

public section
namespace QuantumStorageAreaLaw

open Matrix
open scoped Kronecker

section Embeddings

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}

private def splitConfig (Z : Finset Λ) (q : ℕ) :
    Config Λ q ≃ Config Z q × Config {z : Λ // z ∉ Z} q :=
  Equiv.piEquivPiSubtypeProd (fun z => z ∈ Z) (fun _ => Fin q)

private theorem embedOp_eq (Z : Finset Λ) (O : SpinOp Z q) :
    embedOp Z O = (O ⊗ₖ (1 : SpinOp {z : Λ // z ∉ Z} q)).submatrix
      (splitConfig Z q) (splitConfig Z q) := by
  ext x y
  have h : (∀ z, z ∉ Z → x z = y z) ↔ (splitConfig Z q x).2 = (splitConfig Z q y).2 :=
    ⟨fun h => funext fun z => h z z.2, fun h z hz => congrFun h ⟨z, hz⟩⟩
  simp only [embedOp, of_apply, submatrix_apply, kroneckerMap_apply, one_apply, h,
    mul_ite, mul_one, mul_zero]
  rfl

private theorem embedComplOp_eq (Z : Finset Λ) (E : SpinOp {z : Λ // z ∉ Z} q) :
    embedComplOp Z E = ((1 : SpinOp Z q) ⊗ₖ E).submatrix
      (splitConfig Z q) (splitConfig Z q) := by
  ext x y
  have h : (∀ z ∈ Z, x z = y z) ↔ (splitConfig Z q x).1 = (splitConfig Z q y).1 :=
    ⟨fun h => funext fun z => h z z.2, fun h z hz => congrFun h ⟨z, hz⟩⟩
  simp only [embedComplOp, of_apply, submatrix_apply, kroneckerMap_apply, one_apply, h,
    ite_mul, one_mul, zero_mul]
  rfl

/-- An exterior projection remains an orthogonal projection on the full system. -/
theorem embedComplOp_isOrthProj (Z : Finset Λ) {E : SpinOp {z : Λ // z ∉ Z} q}
    (hE : IsOrthProj E) : IsOrthProj (embedComplOp Z E) := by
  rw [embedComplOp_eq]
  constructor
  · apply IsHermitian.submatrix
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hE.1.eq]
  · rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, hE.2]

/-- Extending by the identity on the exterior preserves Hermiticity. -/
theorem embedOp_isHermitian (Z : Finset Λ) {O : SpinOp Z q} (hO : O.IsHermitian) :
    (embedOp Z O).IsHermitian := by
  rw [embedOp_eq]
  apply IsHermitian.submatrix
  rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hO.eq]

private theorem normSq_split {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ α × β) (v : ι → ℂ) :
    vecNormSq v = ∑ b, vecNormSq (fun a => v (e.symm (a, b))) := by
  unfold vecNormSq
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]

/-- For each fixed exterior configuration the embedded matrix acts as the same local matrix. -/
private theorem tensorIdentity_bound {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq β] (e : ι ≃ α × β) {A : Matrix α α ℂ} {c : ℝ} (hA : OpNormLe A c) :
    OpNormLe ((A ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e) c := by
  refine ⟨hA.1, fun v => ?_⟩
  rw [normSq_split e, normSq_split e v, Finset.mul_sum, submatrix_mulVec_equiv]
  apply Finset.sum_le_sum
  intro b _
  have hslice : (fun a => (((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ (v ∘ e.symm)) ∘ e)
      (e.symm (a, b))) = A *ᵥ (fun a => v (e.symm (a, b))) := by
    funext a
    simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, mul_ite]
  rw [hslice]
  exact hA.2 _

/-- Every local operator norm bound holds after extending by the exterior identity. -/
theorem embedOp_opNormLe (Z : Finset Λ) {O : SpinOp Z q} {c : ℝ} (hO : OpNormLe O c) :
    OpNormLe (embedOp Z O) c := by
  rw [embedOp_eq]
  exact tensorIdentity_bound _ hO

end Embeddings

section Compression

open scoped Matrix.Norms.L2Operator

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private theorem sandwich_bound {W : Matrix α β ℂ} (hW : ‖W‖ ≤ 1)
    {A : Matrix β β ℂ} {c : ℝ} (hA : OpNormLe A c) : OpNormLe (W * A * Wᴴ) c := by
  rw [opNormLe_iff, l2_opNorm_toEuclideanCLM] at hA ⊢
  calc
    ‖W * A * Wᴴ‖ ≤ ‖W * A‖ * ‖Wᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖W * A‖ := mul_le_of_le_one_right (norm_nonneg _) (by
      rw [l2_opNorm_conjTranspose]
      exact hW)
    _ ≤ ‖W‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) hW
    _ ≤ c := hA

variable {m : ℕ} {P : Matrix α α ℂ} {V : Matrix α (Fin m) ℂ}

private theorem isometry_bound (hV : RangeIsometry V P) : ‖V‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, hV.iso, one_pow, cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

/-- Compression to an orthonormal basis of the band preserves operator norm bounds. -/
theorem RangeIsometry.compress_opNormLe (hV : RangeIsometry V P)
    {A : Matrix α α ℂ} {c : ℝ} (hA : OpNormLe A c) : OpNormLe (Vᴴ * A * V) c := by
  have hv : ‖Vᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose V).le.trans (isometry_bound hV)
  simpa only [conjTranspose_conjTranspose] using sandwich_bound hv hA

private theorem expand_mul (hV : RangeIsometry V P) (K L : Matrix (Fin m) (Fin m) ℂ) :
    (V * K * Vᴴ) * (V * L * Vᴴ) = V * (K * L) * Vᴴ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc V L, ← Matrix.mul_assoc Vᴴ, hV.iso,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- On the range of an isometry the operator norm can be tested in either basis. -/
private theorem expand_bound_iff (hV : RangeIsometry V P) (K : Matrix (Fin m) (Fin m) ℂ)
    (c : ℝ) : OpNormLe (V * K * Vᴴ) c ↔ OpNormLe K c := by
  refine ⟨fun h => ?_, sandwich_bound (isometry_bound hV)⟩
  have ht := hV.compress_opNormLe h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV.iso, Matrix.one_mul,
    Matrix.mul_assoc, hV.iso, Matrix.mul_one] at ht
  exact ht

/-- The full commutator of two projected operators is the isometric image of the
commutator of their band matrices. In particular the norm tests agree in both directions. -/
theorem RangeIsometry.commutator_opNormLe_iff (hV : RangeIsometry V P)
    (A B : Matrix α α ℂ) (c : ℝ) :
    OpNormLe ((P * A * P) * (P * B * P) - (P * B * P) * (P * A * P)) c ↔
      OpNormLe ((Vᴴ * A * V) * (Vᴴ * B * V) - (Vᴴ * B * V) * (Vᴴ * A * V)) c := by
  have h (M : Matrix α α ℂ) : P * M * P = V * (Vᴴ * M * V) * Vᴴ := by
    rw [← hV.range_eq]
    simp only [Matrix.mul_assoc]
  rw [h A, h B, expand_mul hV, expand_mul hV, ← Matrix.sub_mul, ← Matrix.mul_sub,
    expand_bound_iff hV]

/-- A unitary change of basis leaves the range projection unchanged. -/
theorem RangeIsometry.rotate (hV : RangeIsometry V P) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : Uᴴ * U = 1) : RangeIsometry (V * U) P := by
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso,
      Matrix.one_mul, hU]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, mul_eq_one_comm.mp hU,
      Matrix.one_mul, hV.range_eq]

omit [DecidableEq α] in
private theorem compression_entry (W : Matrix α (Fin m) ℂ) (A : Matrix α α ℂ)
    (i j : Fin m) :
    vecInner (fun x => W x i) (A.mulVec (fun x => W x j)) = (Wᴴ * A * W) i j := by
  rw [Matrix.mul_assoc]
  rfl

end Compression

/-- A single threshold works on every region and every band of dimension at most `g`.
Rotating the columns gives the off-diagonal bounds needed for exterior pins. -/
theorem exists_offDiagonal_of_isDeltaCommuting (η : ℝ) (hη : 0 < η) {g : ℕ} (hg : 1 ≤ g) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q m : ℕ}, m ≤ g →
        ∀ (P : SpinOp Λ q) (V : Matrix (Config Λ q) (Fin m) ℂ) (Z : Finset Λ),
        RangeIsometry V P → IsDeltaCommuting P Z δ →
        ∃ V' : Matrix (Config Λ q) (Fin m) ℂ, RangeIsometry V' P ∧
          ∀ O : SpinOp Z q, O.IsHermitian → OpNormLe O 1 →
            ∀ i j : Fin m, i ≠ j →
              ‖vecInner (fun x => V' x i) ((embedOp Z O).mulVec (fun x => V' x j))‖ ≤ η := by
  obtain ⟨δ, hd, hdiag⟩ := lem_5_4_near_diag_proof η hη g hg
  refine ⟨min δ 1, lt_min hd zero_lt_one, min_le_right _ _, ?_⟩
  intro Λ _ _ q m hm P V Z hV hcomm
  let 𝒦 : Set (Matrix (Fin m) (Fin m) ℂ) :=
    {K | ∃ O : SpinOp Z q, O.IsHermitian ∧ OpNormLe O 1 ∧ K = Vᴴ * embedOp Z O * V}
  obtain ⟨U, hU, hsmall⟩ := hdiag m hm 𝒦 (by
    rintro _ ⟨O, ho, hn, rfl⟩
    exact ⟨isHermitian_conjTranspose_mul_mul V (embedOp_isHermitian Z ho),
      hV.compress_opNormLe (embedOp_opNormLe Z hn)⟩) (by
    rintro _ ⟨O, ho, hn, rfl⟩ _ ⟨O', ho', hn', rfl⟩
    have hc := (hV.commutator_opNormLe_iff (embedOp Z O) (embedOp Z O') _).mp
      (hcomm O O' ho hn ho' hn')
    exact opNormLe_iff.mpr ((opNormLe_iff.mp hc).trans (min_le_left _ _)))
  refine ⟨V * U, hV.rotate hU, ?_⟩
  intro O ho hn i j hij
  have h := hsmall _ ⟨O, ho, hn, rfl⟩ i j hij
  rw [compression_entry, conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h

/-- Choose one noncommuting witness pair in each bad region and pack the compressed
matrices using the cross-commutator bounds between distinct regions. -/
theorem isDeltaBad_packing {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q m g N : ℕ}
    (hm : m ≤ g) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (P : SpinOp Λ q) (V : Matrix (Config Λ q) (Fin m) ℂ) (hV : RangeIsometry V P)
    (Z : Fin N → Finset Λ) (hBad : ∀ i, IsDeltaBad P (Z i) δ)
    (hCross : ∀ i j, i ≠ j → ∀ (O : SpinOp (Z i) q) (O' : SpinOp (Z j) q),
      O.IsHermitian → OpNormLe O 1 → O'.IsHermitian → OpNormLe O' 1 →
      let K := P * embedOp (Z i) O * P
      let K' := P * embedOp (Z j) O' * P
      OpNormLe (K * K' - K' * K) (δ / 4)) :
    (N : ℝ) ≤ (1 + 16 / δ) ^ (2 * g ^ 2) := by
  unfold IsDeltaBad IsDeltaCommuting at hBad
  push Not at hBad
  choose O O' ho hn ho' hn' hc using hBad
  refine lem_5_3_packing_proof hm δ hδ0 hδ1
    (fun i => Vᴴ * embedOp (Z i) (O i) * V)
    (fun i => Vᴴ * embedOp (Z i) (O' i) * V)
    (fun i => isHermitian_conjTranspose_mul_mul V (embedOp_isHermitian _ (ho i)))
    (fun i => hV.compress_opNormLe (embedOp_opNormLe _ (hn i)))
    (fun i => isHermitian_conjTranspose_mul_mul V (embedOp_isHermitian _ (ho' i)))
    (fun i => hV.compress_opNormLe (embedOp_opNormLe _ (hn' i))) ?_ ?_
  · intro i h
    exact hc i ((hV.commutator_opNormLe_iff _ _ _).mpr h)
  · intro i j hij
    exact (hV.commutator_opNormLe_iff _ _ _).mp
      (hCross i j hij (O i) (O' j) (ho i) (hn i) (ho' j) (hn' j))

end QuantumStorageAreaLaw
