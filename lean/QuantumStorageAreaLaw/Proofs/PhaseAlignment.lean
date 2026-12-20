-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Proofs.MatrixCore

@[expose] public section

namespace QuantumStorageAreaLaw

open scoped ComplexOrder

/-- Choose the phase of a ground state to align its overlap with a unit vector,
while retaining any smaller nonnegative lower bound on the gap. -/
theorem phaseAlignment {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℂ} {u v : α → ℂ} {e gap gap' : ℝ}
    (hg : HasUniqueGroundState G u e gap) (hv : vecNormSq v = 1)
    (hpos : 0 ≤ gap') (hsmall : gap' ≤ gap) :
    ∃ u' : α → ℂ, HasUniqueGroundState G u' e gap' ∧
      vecNorm (u' - v) ≤ Real.sqrt 2 * pureTraceDist u v := by
  obtain ⟨c, hc, hphase⟩ := Complex.exists_norm_mul_eq_self (vecInner u v)
  have hcancel : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow,
      Complex.ofReal_one]
  have hunit : vecNormSq (c • u) = 1 := by
    rw [vecNormSq_smul, hc, hg.unit, one_pow, one_mul]
  refine ⟨c • u, ⟨hg.h_herm, hunit, ?_, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_smul, hg.eig, smul_comm]
  · have hinv : ketBra (c • u) (c • u) = ketBra u u := by
      refine Matrix.ext_iff_mulVec.mpr fun x => ?_
      rw [ketBra_mulVec, vecInner_smul_left, smul_comm _ c, smul_smul, ← mul_assoc,
        hcancel, one_mul, ketBra_mulVec]
    have hproj : IsOrthProj (ketBra u u) := by
      refine ⟨ketBra_isHermitian u, Matrix.ext_iff_mulVec.mpr fun x => ?_⟩
      rw [← Matrix.mulVec_mulVec, ketBra_mulVec, ketBra_mulVec, vecInner_smul_right,
        vecInner_self, hg.unit, Complex.ofReal_one, mul_one]
    have hperp := isOrthProj_sub_one hproj
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self (1 - ketBra u u)
    rw [hperp.1.eq, hperp.2] at hpsd
    have hgap := hg.gap
    rw [hinv]
    unfold MatrixLe at hgap ⊢
    have hbounds : (gap' : ℂ) ∈ Set.Icc 0 (gap : ℂ) :=
      ⟨Complex.zero_le_real.mpr hpos, Complex.real_le_real.mpr hsmall⟩
    have hdiff := hpsd.smul (sub_nonneg.mpr hbounds.2)
    rw [sub_smul] at hdiff
    simpa only [sub_add_sub_cancel] using hgap.add hdiff
  · have halign : (vecInner (c • u) v).re = ‖vecInner u v‖ := by
      conv_lhs =>
        rw [vecInner_smul_left, ← hphase, ← mul_assoc, mul_comm (star c), hcancel,
          one_mul, Complex.ofReal_re]
    have hcs := vecInner_cauchy_schwarz_sq u v
    rw [hg.unit, hv, one_mul] at hcs
    have hle := (sq_le_one_iff₀ (norm_nonneg _)).mp hcs
    unfold vecNorm pureTraceDist
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    rw [vecNormSq_sub, hunit, hv, halign]
    linarith only [sq_le (norm_nonneg _) hle]

end QuantumStorageAreaLaw
