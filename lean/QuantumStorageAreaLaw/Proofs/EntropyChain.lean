-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy accounting for the two families of retained cells. -/

public section
namespace QuantumStorageAreaLaw
namespace EntropyChain

variable {q L D : ℕ} (ent : QuantumEntropyLaws q)
  {ψ : Config (Site L) q × Fin D → ℂ} (hψ : vecNormSq ψ = 1)

include hψ

theorem subadd {A B : Finset (Site L)} (hd : Disjoint A B) (ref : Bool) :
    ent.S ψ (A ∪ B, ref) ≤ ent.S ψ (A, false) + ent.S ψ (B, ref) := by
  have hs := ent.ssa ψ (A, false) (B, ref) (∅, false) hψ
    ⟨hd, by simp⟩ (by simp [subsysDisjoint]) (by simp [subsysDisjoint])
  simpa [subsysUnion, ent.empty ψ hψ] using hs

/-- Data processing on the reference side of the cut. -/
theorem enlarge {X U Y : Finset (Site L)} (hxy : Disjoint X Y) (hu : U ⊆ Y) :
    mutualInfo (ent.S ψ) (X, false) (U, true) ≤ mutualInfo (ent.S ψ) (X, false) (Y, true) := by
  have hs := ent.ssa ψ (X, false) (Y \ U, false) (U, true) hψ
    ⟨hxy.mono_right Finset.sdiff_subset, by simp⟩ ⟨hxy.mono_right hu, by simp⟩
    ⟨Finset.sdiff_disjoint, by simp⟩
  simp only [subsysUnion, Bool.false_or, Finset.union_assoc, Finset.sdiff_union_of_subset hu] at hs
  simp only [mutualInfo, subsysUnion, Bool.false_or]
  linarith

theorem conditional_le {X U Y : Finset (Site L)} (hd : Disjoint X Y) (hu : U ⊆ Y) :
    condMutualInfo (ent.S ψ) (X, false) (∅, true) (U, false) ≤
      mutualInfo (ent.S ψ) (X, false) (Y, true) := by
  refine le_trans ?_ (enlarge ent hψ hd hu)
  have hs := subadd ent hψ (hd.mono_right hu) false
  simp only [condMutualInfo, mutualInfo, subsysUnion, Finset.empty_union, Finset.union_empty,
    Bool.false_or, Bool.true_or]
  linarith

/-- The conditioning set is the union of the cells already added. -/
theorem family {ι : Type*} [DecidableEq ι] (X : ι → Finset (Site L))
    {C : ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t →
      condMutualInfo (ent.S ψ) (X i, false) (∅, true) (t.biUnion X, false) ≤ C) :
    mutualInfo (ent.S ψ) (s.biUnion X, false) (∅, true) ≤ (s.card : ℝ) * C := by
  induction s using Finset.induction_on with
  | empty => simp [mutualInfo, subsysUnion, ent.empty ψ hψ]
  | @insert i s hi ih =>
    have hsub := Finset.subset_insert i s
    have hp := ih (fun j hj t ht hne => h j (hsub hj) t (ht.trans hsub) hne)
    have hc := h i (Finset.mem_insert_self _ _) s hsub hi
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    simp only [condMutualInfo, mutualInfo, subsysUnion, Finset.empty_union, Finset.union_empty,
      Bool.false_or, Bool.true_or] at hp hc ⊢
    linarith

/-- Two applications of subadditivity charge a disjoint additional register
to twice its own entropy. -/
theorem tip {B T : Finset (Site L)} (hd : Disjoint B T) :
    mutualInfo (ent.S ψ) (B ∪ T, false) (∅, true) ≤
      mutualInfo (ent.S ψ) (B, false) (∅, true) + 2 * ent.S ψ (T, false) := by
  have h₁ := subadd ent hψ hd false
  have ht : Disjoint T (B ∪ T)ᶜ := Finset.disjoint_left.mpr (by
    intro x hx hxc
    exact Finset.mem_compl.mp hxc (Finset.mem_union_right _ hx))
  have h₂ := subadd ent hψ ht false
  have heq : T ∪ (B ∪ T)ᶜ = Bᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl]
    have hn : x ∈ B → x ∉ T := fun h => Finset.disjoint_left.mp hd h
    tauto
  rw [heq] at h₂
  simp only [mutualInfo, subsysUnion, Bool.false_or, Finset.union_empty]
  rw [ent.purity ψ (B ∪ T, true) hψ, ent.purity ψ (B, true) hψ]
  simp only [subsysCompl, Bool.not_true]
  linarith

theorem cancel {A B T : Finset (Site L)} (hcov : A ∪ (B ∪ T) = Finset.univ)
    (hd : Disjoint B T) :
    2 * ent.S ψ (∅, true) ≤ mutualInfo (ent.S ψ) (A, false) (∅, true) +
      mutualInfo (ent.S ψ) (B, false) (∅, true) + 2 * ent.S ψ (T, false) := by
  have hu : Aᶜ ⊆ B ∪ T := by
    intro x hx
    have hh : x ∈ A ∪ (B ∪ T) := hcov.symm ▸ Finset.mem_univ x
    exact (Finset.mem_union.mp hh).resolve_left (Finset.mem_compl.mp hx)
  have hm : mutualInfo (ent.S ψ) (Aᶜ, false) (∅, true) ≤
      mutualInfo (ent.S ψ) (B ∪ T, false) (∅, true) := by
    have hs := ent.ssa ψ (∅, true) ((B ∪ T) \ Aᶜ, false) (Aᶜ, false) hψ
      (by simp [subsysDisjoint]) (by simp [subsysDisjoint]) ⟨Finset.sdiff_disjoint, by simp⟩
    simp only [subsysUnion, Bool.false_or, Bool.true_or, Finset.empty_union,
      Finset.sdiff_union_of_subset hu] at hs
    simp only [mutualInfo, subsysUnion, Bool.false_or, Finset.union_empty]
    linarith
  have heq : mutualInfo (ent.S ψ) (A, false) (∅, true) +
      mutualInfo (ent.S ψ) (Aᶜ, false) (∅, true) = 2 * ent.S ψ (∅, true) := by
    simp only [mutualInfo, subsysUnion, Bool.false_or, Finset.union_empty]
    rw [ent.purity ψ (A, true) hψ, ent.purity ψ (Aᶜ, true) hψ]
    simp only [subsysCompl, Bool.not_true, compl_compl]
    ring
  linarith only [heq, hm, tip ent hψ hd]

end EntropyChain
end QuantumStorageAreaLaw
