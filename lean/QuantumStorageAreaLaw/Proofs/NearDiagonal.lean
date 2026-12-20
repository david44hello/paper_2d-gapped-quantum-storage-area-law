-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness and approximate simultaneous diagonalization. -/

public section
open TopologicalSpace Set Module
open scoped InnerProductSpace

namespace GeometricStorage

/-- A continuous pairwise test on a compact set can be relaxed uniformly
whenever its exact solutions are covered by open conditions on whole families. -/
theorem uniformPairTest {X B : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (f : X × X → ℝ) (hf : Continuous f)
    (U : B → Set X) (ho : ∀ b, IsOpen (U b))
    (hex : ∀ S : Set X, S ⊆ K → (∀ x ∈ S, ∀ y ∈ S, f (x, y) ≤ 0) → ∃ b, S ⊆ U b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set X, S ⊆ K →
      (∀ x ∈ S, ∀ y ∈ S, f (x, y) ≤ δ) → ∃ b, S ⊆ U b := by
  let good : Set (Compacts X) := ⋃ b, {S | (S : Set X) ⊆ U b}
  have hopen : IsOpen good := isOpen_iUnion fun b => Compacts.isOpen_subsets_of_isOpen (ho b)
  have hbad := (Compacts.isCompact_subsets_of_isCompact hK).inter_right hopen.isClosed_compl
  let test (δ : Set.Ioi (0 : ℝ)) : Set (Compacts X) :=
    {S | (S : Set X) ×ˢ (S : Set X) ⊆ {p | f p ≤ δ.val}}
  have hc (δ) : IsClosed (test δ) := by
    have hprod : Continuous (fun S : Compacts X => S ×ˢ S) :=
      Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id)
    exact (Compacts.isClosed_subsets_of_isClosed (isClosed_le hf (continuous_const
      (y := δ.val)))).preimage hprod
  have hd : Directed (· ⊇ ·) test := by
    intro a b
    refine ⟨min a b, fun _ hm _ hp => ?_, fun _ hm _ hp => ?_⟩
    · exact le_trans (show f _ ≤ (min a b).val from hm hp) (show (min a b).val ≤ a.val from min_le_left a b)
    · exact le_trans (show f _ ≤ (min a b).val from hm hp) (show (min a b).val ≤ b.val from min_le_right a b)
  have hi : Disjoint ({S : Compacts X | (S : Set X) ⊆ K} ∩ goodᶜ) (⋂ δ, test δ) := by
    rw [Set.disjoint_left]
    intro S hs ht
    obtain ⟨b, hb⟩ := hex S hs.1 (by
      intro x hx y hy
      by_contra! h
      let r : Set.Ioi (0 : ℝ) := ⟨f (x,y) / 2, half_pos h⟩
      exact (half_lt_self h).not_ge
        (show f (x, y) ≤ r.val from (mem_iInter.mp ht r) (Set.mk_mem_prod hx hy)))
    exact hs.2 (mem_iUnion.mpr ⟨b, hb⟩)
  let _ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨δ, hδ⟩ := hbad.elim_directed_family_closed test hc hi hd
  refine ⟨δ, δ.property, ?_⟩
  intro S hS hs
  let T : Compacts X := ⟨closure S, hK.of_isClosed_subset isClosed_closure
    (closure_minimal hS hK.isClosed)⟩
  have hT : T ∈ test δ := by
    change closure S ×ˢ closure S ⊆ {p | f p ≤ δ.val}
    rw [← closure_prod_eq]
    exact closure_minimal (fun p hp => hs p.1 hp.1 p.2 hp.2) (isClosed_le hf continuous_const)
  have hgood : T ∈ good := by
    by_contra hn
    exact (Set.disjoint_left.mp hδ) (a := T) ⟨closure_minimal hS hK.isClosed, hn⟩ hT
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hgood
  exact ⟨b, subset_closure.trans hb⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Take bases in the nonzero joint eigenspaces, even for an infinite family. -/
theorem jointBasis {m : ℕ} (hm : finrank ℂ E = m) {ι : Type*}
    (T : ι → E →ₗ[ℂ] E) (hs : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ b : OrthonormalBasis (Fin m) ℂ E, ∀ k i j, i ≠ j →
      ⟪b i, T k (b j)⟫_ℂ = 0 := by
  classical
  let V := fun χ : ι → ℂ => ⨅ k, Module.End.eigenspace (T k) (χ k)
  have hOrth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  have htop : iSup V = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs
    (fun i j _ => hc i j)
  let I := {χ // V χ ≠ ⊥}
  let _ : Fintype I := (Submodule.finite_ne_bot_of_iSupIndep (N := V) hOrth.independent).fintype
  have ho := hOrth.comp (Subtype.val_injective (p := fun χ => V χ ≠ ⊥))
  have hInt : DirectSum.IsInternal (fun χ : I => V χ.val) := by
    apply ho.isInternal_iff.mpr
    rw [iSup_ne_bot_subtype V, htop, Submodule.top_orthogonal_eq_bot]
  let b := hInt.subordinateOrthonormalBasis hm ho
  refine ⟨b, ?_⟩
  intro k i j hij
  let χ := hInt.subordinateOrthonormalBasisIndex hm j ho
  have hmem : b j ∈ V χ.val := hInt.subordinateOrthonormalBasis_subordinate hm j ho
  have hk : b j ∈ Module.End.eigenspace (T k) (χ.val k) :=
    (Submodule.mem_iInf _).mp hmem k
  rw [Module.End.mem_eigenspace_iff.mp hk, inner_smul_right, b.inner_eq_zero hij, mul_zero]

/-- Uniform approximate diagonalization of any family of Hermitian contractions
on one finite-dimensional complex Hilbert space. -/
theorem nearDiagonal [CompleteSpace E] {m : ℕ} (hm : finrank ℂ E = m) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set (E →L[ℂ] E),
      (∀ A ∈ S, IsSelfAdjoint A ∧ ‖A‖ ≤ 1) →
      (∀ A ∈ S, ∀ B ∈ S, ‖A * B - B * A‖ ≤ δ) →
      ∃ b : OrthonormalBasis (Fin m) ℂ E, ∀ A ∈ S, ∀ i j, i ≠ j →
        ‖⟪b i, A (b j)⟫_ℂ‖ ≤ η := by
  let K := {A : E →L[ℂ] E | IsSelfAdjoint A} ∩ Metric.closedBall 0 1
  let U := fun b : OrthonormalBasis (Fin m) ℂ E =>
    ⋂ i, ⋂ j, {A : E →L[ℂ] E | i ≠ j → ‖⟪b i, A (b j)⟫_ℂ‖ < η}
  have hK : IsCompact K := by
    have hs : IsClosed {A : E →L[ℂ] E | IsSelfAdjoint A} :=
      isClosed_eq continuous_star continuous_id
    let _ := FiniteDimensional.proper ℂ (E →L[ℂ] E)
    exact (isCompact_closedBall _ _).inter_left hs
  have hu : ∀ b, IsOpen (U b) := by
    intro b
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_implies]
      exact isOpen_lt (by fun_prop) continuous_const
  let f := fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => ‖p.1 * p.2 - p.2 * p.1‖
  have hf : Continuous f := by unfold f; fun_prop
  have hex : ∀ S : Set (E →L[ℂ] E), S ⊆ K →
      (∀ A ∈ S, ∀ B ∈ S, f (A, B) ≤ 0) → ∃ b, S ⊆ U b := by
    intro S hS hc
    let T : S → E →ₗ[ℂ] E := fun A => A.val.toLinearMap
    have hs : ∀ A, (T A).IsSymmetric := fun A =>
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hS A.property).1
    have hcomm : ∀ A B, Commute (T A) (T B) := by
      intro A B
      have heq : A.val * B.val = B.val * A.val :=
        sub_eq_zero.mp (norm_eq_zero.mp ((show ‖A.val * B.val - B.val * A.val‖ ≤ 0 from
          hc _ A.property _ B.property).antisymm (norm_nonneg _)))
      exact congrArg ContinuousLinearMap.toLinearMap heq
    obtain ⟨b, hb⟩ := jointBasis hm T hs hcomm
    refine ⟨b, fun A ha => Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j hij => ?_⟩
    change ‖⟪b i, T ⟨A, ha⟩ (b j)⟫_ℂ‖ < η
    rwa [hb _ i j hij, norm_zero]
  obtain ⟨δ, hd, hall⟩ := uniformPairTest hK f hf U hu hex
  refine ⟨δ, hd, ?_⟩
  intro S hS hc
  obtain ⟨b, hb⟩ := hall S (fun A ha => ⟨(hS _ ha).1, by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hS _ ha).2⟩) hc
  exact ⟨b, fun A ha i j hij => (Set.mem_iInter.mp (Set.mem_iInter.mp (hb ha) i) j hij).le⟩

/-- The tolerance can be chosen before the band dimension is known. -/
theorem nearDiagonalUniform (g : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ≤ g, ∀ S : Set (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)),
      (∀ A ∈ S, IsSelfAdjoint A ∧ ‖A‖ ≤ 1) →
      (∀ A ∈ S, ∀ B ∈ S, ‖A * B - B * A‖ ≤ δ) →
      ∃ b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)), ∀ A ∈ S, ∀ i j, i ≠ j →
        ‖⟪b i, A (b j)⟫_ℂ‖ ≤ η := by
  induction g with
  | zero =>
    obtain ⟨δ, hd, h⟩ := nearDiagonal (m := 0) (finrank_euclideanSpace_fin (𝕜 := ℂ)) hη
    refine ⟨δ, hd, fun m hm => ?_⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact h
  | succ g ih =>
    obtain ⟨δ, hd, h⟩ := nearDiagonal (m := g+1) (finrank_euclideanSpace_fin (𝕜 := ℂ)) hη
    obtain ⟨ε, he, ih⟩ := ih
    refine ⟨min δ ε, lt_min hd he, fun m hm S hs hc => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact h S hs (fun a ha b hb => (hc a ha b hb).trans (min_le_left _ _))
    · exact ih m (Nat.le_of_lt_succ hlt) S hs
        (fun a ha b hb => (hc a ha b hb).trans (min_le_right _ _))

end GeometricStorage
