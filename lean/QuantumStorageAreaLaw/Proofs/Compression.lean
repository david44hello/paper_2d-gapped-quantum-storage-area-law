-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumStorageAreaLaw.Proofs.MatrixCore

/-!
# Proof of Theorem 2.2, Step 1 (Exterior spectral energy compression)

Unconditional finite-dimensional proof of the discarded-norm bound, compressed
ground-energy upper bound, Cauchy interlacing spectral gap $\ge \tfrac{3}{4}\Delta_0$,
and pure-state trace-distance stability under compressing an exterior bath Hamiltonian
$K \ge 0$ (with $\min\operatorname{spec} K = 0$) to energies $\le \Lambda_{\mathrm{cut}}$.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

private lemma kronecker_one_isHermitian {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Matrix β β ℂ} (hM : M.IsHermitian) :
    ((1 : Matrix α α ℂ) ⊗ₖ M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hM.eq]

private lemma kronecker_one_isOrthProj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {Q : Matrix β β ℂ} (hQ : IsOrthProj Q) :
    IsOrthProj ((1 : Matrix α α ℂ) ⊗ₖ Q) := by
  refine ⟨kronecker_one_isHermitian hQ.1, ?_⟩
  rw [← Matrix.mul_kronecker_mul, mul_one, hQ.2]

private lemma kronecker_one_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix β β ℂ) (v : α × β → ℂ) (a : α) (b : β) :
    (((1 : Matrix α α ℂ) ⊗ₖ M).mulVec v) (a, b) = M.mulVec (fun b' => v (a, b')) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha'.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma kronecker_one_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Matrix β β ℂ} (hM : M.PosSemidef) :
    ((1 : Matrix α α ℂ) ⊗ₖ M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨kronecker_one_isHermitian hM.isHermitian, fun v => ?_⟩
  have hsum : star v ⬝ᵥ ((1 : Matrix α α ℂ) ⊗ₖ M).mulVec v =
      ∑ a : α, star (fun b => v (a, b)) ⬝ᵥ M.mulVec (fun b => v (a, b)) := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [kronecker_one_mulVec]
  rw [hsum]
  exact Finset.sum_nonneg (fun a _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (fun b => v (a, b)))

private lemma kronecker_one_matrixLe {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A B : Matrix β β ℂ} (h : MatrixLe A B) :
    MatrixLe ((1 : Matrix α α ℂ) ⊗ₖ A) ((1 : Matrix α α ℂ) ⊗ₖ B) := by
  unfold MatrixLe at h ⊢
  have hsub : (1 : Matrix α α ℂ) ⊗ₖ B - (1 : Matrix α α ℂ) ⊗ₖ A =
      (1 : Matrix α α ℂ) ⊗ₖ (B - A) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [hsub]
  exact kronecker_one_posSemidef h

/-- Step 1a: `-C_V ≤ E₀ ≤ C_V`. -/
private lemma step1_energy_bounds
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (K : Matrix β β ℂ) (V : Matrix (α × β) (α × β) ℂ)
    (ω : α × β → ℂ) (E₀ Δ₀ C_V : ℝ)
    (hK_psd : K.PosSemidef)
    (hK_zero : ∃ φ₀ : β → ℂ, vecNormSq φ₀ = 1 ∧ K.mulVec φ₀ = 0)
    (hV_norm : OpNormLe V C_V)
    (hΔ₀ : 0 < Δ₀)
    (hGS : HasUniqueGroundState ((1 : Matrix α α ℂ) ⊗ₖ K + V) ω E₀ Δ₀) :
    -C_V ≤ E₀ ∧ E₀ ≤ C_V := by
  set K_tot : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ K
  have hK_tot_psd : K_tot.PosSemidef := kronecker_one_posSemidef hK_psd
  constructor
  · have h1 : E₀ = (vecInner ω ((K_tot + V).mulVec ω)).re := by
      rw [hGS.eig, vecInner_smul_right, vecInner_self, hGS.unit]; simp
    have h2 : (vecInner ω ((K_tot + V).mulVec ω)).re =
        (vecInner ω (K_tot.mulVec ω)).re + (vecInner ω (V.mulVec ω)).re := by
      rw [Matrix.add_mulVec, vecInner_add_right, Complex.add_re]
    have hKnn : 0 ≤ (vecInner ω (K_tot.mulVec ω)).re := posSemidef_quad_nonneg hK_tot_psd ω
    have hVbd : |(vecInner ω (V.mulVec ω)).re| ≤ C_V := by
      have h1' := Complex.abs_re_le_norm (vecInner ω (V.mulVec ω))
      have h2' := opNormLe_quad hV_norm ω ω
      have hnw : vecNorm ω = 1 := by unfold vecNorm; rw [hGS.unit, Real.sqrt_one]
      rw [hnw, mul_one, mul_one] at h2'
      linarith
    linarith [(abs_le.mp hVbd).1]
  · have hne : Nonempty (α × β) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hu := hGS.unit
      simp [vecNormSq] at hu
    obtain ⟨a₀, _⟩ := hne
    obtain ⟨φ₀, hφ₀_unit, hφ₀_zero⟩ := hK_zero
    let test : α × β → ℂ := fun p => if p.1 = a₀ then φ₀ p.2 else 0
    have htest_unit : vecNormSq test = 1 := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
      · simp only [test, ↓reduceIte]; exact hφ₀_unit
      · intro a _ ha; simp [test, ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hKtest : K_tot.mulVec test = 0 := by
      funext ⟨a, b⟩
      dsimp [K_tot]
      rw [kronecker_one_mulVec]
      by_cases ha : a = a₀
      · subst ha
        have hfun : (fun b' => test (a, b')) = φ₀ := by funext b'; simp [test]
        rw [hfun, hφ₀_zero]; rfl
      · have hfun : (fun b' => test (a, b')) = 0 := by funext b'; simp [test, ha]
        rw [hfun, Matrix.mulVec_zero]; rfl
    have hgs_lo := hasUniqueGroundState_quad_ge hGS hΔ₀.le test
    have hVtest : (vecInner test ((K_tot + V).mulVec test)).re ≤ C_V := by
      rw [Matrix.add_mulVec, hKtest, zero_add]
      have h1 := Complex.re_le_norm (vecInner test (V.mulVec test))
      have h2 := opNormLe_quad hV_norm test test
      have hnt : vecNorm test = 1 := by unfold vecNorm; rw [htest_unit, Real.sqrt_one]
      rw [hnt, mul_one, mul_one] at h2
      linarith
    rw [htest_unit, mul_one] at hgs_lo
    linarith

/-- Step 1b: discarded norm bound `‖(1 - Q_tot) ω‖ ≤ C_V / (Λ_cut - C_V)`. -/
private lemma step1_discarded_norm
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (K_tot Qp V : Matrix (α × β) (α × β) ℂ)
    (ω : α × β → ℂ) (E₀ Δ₀ C_V Λ_cut : ℝ)
    (hK_herm : K_tot.IsHermitian)
    (hQp_proj : IsOrthProj Qp)
    (hQpK : Qp * K_tot = K_tot * Qp)
    (hK_hi : MatrixLe ((Λ_cut : ℂ) • Qp) (Qp * K_tot * Qp))
    (hV_norm : OpNormLe V C_V)
    (hE₀_le : E₀ ≤ C_V)
    (hC_V : 0 ≤ C_V)
    (hΛ_sub_pos : 0 < Λ_cut - C_V)
    (hGS : HasUniqueGroundState (K_tot + V) ω E₀ Δ₀) :
    vecNorm (Qp.mulVec ω) ≤ C_V / (Λ_cut - C_V) := by
  have heq : (K_tot - (E₀ : ℂ) • 1).mulVec (Qp.mulVec ω) = -(Qp.mulVec (V.mulVec ω)) := by
    have h0 : ((K_tot + V) - (E₀ : ℂ) • 1).mulVec ω = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hGS.eig, sub_self]
    have hQp0 : Qp.mulVec (((K_tot + V) - (E₀ : ℂ) • 1).mulVec ω) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    have hcomm : Qp * (K_tot - (E₀ : ℂ) • 1) = (K_tot - (E₀ : ℂ) • 1) * Qp := by
      rw [mul_sub, sub_mul, hQpK, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    have hsplit : (K_tot + V) - (E₀ : ℂ) • 1 = (K_tot - (E₀ : ℂ) • 1) + V := by abel
    have h1 : Qp.mulVec (((K_tot + V) - (E₀ : ℂ) • 1).mulVec ω) =
        (K_tot - (E₀ : ℂ) • 1).mulVec (Qp.mulVec ω) + Qp.mulVec (V.mulVec ω) := by
      rw [hsplit, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hcomm,
          ← Matrix.mulVec_mulVec]
    rw [h1] at hQp0
    exact eq_neg_of_add_eq_zero_left hQp0
  have hQp_idem : Qp.mulVec (Qp.mulVec ω) = Qp.mulVec ω := by
    rw [Matrix.mulVec_mulVec, hQp_proj.2]
  have h_lo : (Λ_cut - E₀) * vecNormSq (Qp.mulVec ω) ≤
      (vecInner (Qp.mulVec ω) ((K_tot - (E₀ : ℂ) • 1).mulVec (Qp.mulVec ω))).re := by
    have hL_h : ((Λ_cut : ℂ) • Qp).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQp_proj.1.eq]
    have hR_h : (Qp * K_tot * Qp).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hQp_proj.1.eq, hK_herm.eq, Matrix.mul_assoc]
    have hq := (matrixLe_iff_quad hL_h hR_h).mp hK_hi (Qp.mulVec ω)
    have hL_eq : (vecInner (Qp.mulVec ω) (((Λ_cut : ℂ) • Qp).mulVec (Qp.mulVec ω))).re =
        Λ_cut * vecNormSq (Qp.mulVec ω) := by
      rw [Matrix.smul_mulVec, hQp_idem, vecInner_smul_right, vecInner_self]; simp
    have hR_eq : (vecInner (Qp.mulVec ω) ((Qp * K_tot * Qp).mulVec (Qp.mulVec ω))).re =
        (vecInner (Qp.mulVec ω) (K_tot.mulVec (Qp.mulVec ω))).re := by
      rw [vecInner_sandwich Qp K_tot hQp_proj.1, hQp_idem]
    rw [hL_eq, hR_eq] at hq
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_sub_right,
        vecInner_smul_right, vecInner_self, Complex.sub_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have h_hi : (vecInner (Qp.mulVec ω) ((K_tot - (E₀ : ℂ) • 1).mulVec (Qp.mulVec ω))).re ≤
      C_V * vecNorm (Qp.mulVec ω) := by
    rw [heq]
    have hneg : vecInner (Qp.mulVec ω) (-(Qp.mulVec (V.mulVec ω))) =
        -vecInner (Qp.mulVec ω) (V.mulVec ω) := by
      have h1 : vecInner (Qp.mulVec ω) (-(Qp.mulVec (V.mulVec ω))) =
          -vecInner (Qp.mulVec ω) (Qp.mulVec (V.mulVec ω)) := by
        unfold vecInner; simp [Finset.sum_neg_distrib]
      rw [h1]
      congr 1
      calc vecInner (Qp.mulVec ω) (Qp.mulVec (V.mulVec ω))
          = vecInner ω (Qpᴴ.mulVec (Qp.mulVec (V.mulVec ω))) := vecInner_mulVec_left Qp ω _
        _ = vecInner ω (Qp.mulVec (V.mulVec ω)) := by rw [hQp_proj.1.eq, Matrix.mulVec_mulVec, hQp_proj.2]
        _ = vecInner (Qp.mulVec ω) (V.mulVec ω) := by rw [vecInner_mulVec_left, hQp_proj.1.eq]
    rw [hneg, Complex.neg_re]
    have h1 := Complex.abs_re_le_norm (vecInner (Qp.mulVec ω) (V.mulVec ω))
    have h2 := opNormLe_quad hV_norm (Qp.mulVec ω) ω
    have hnw : vecNorm ω = 1 := by unfold vecNorm; rw [hGS.unit, Real.sqrt_one]
    rw [hnw, mul_one] at h2
    linarith [(abs_le.mp (le_trans h1 h2)).1]
  have h1 : (Λ_cut - C_V) * vecNorm (Qp.mulVec ω) ^ 2 ≤ C_V * vecNorm (Qp.mulVec ω) := by
    rw [vecNorm_sq]
    have hnn := vecNormSq_nonneg (Qp.mulVec ω)
    nlinarith
  rw [le_div_iff₀ hΛ_sub_pos]
  by_cases hz : vecNorm (Qp.mulVec ω) = 0
  · rw [hz, zero_mul]; exact hC_V
  · have hpos : 0 < vecNorm (Qp.mulVec ω) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hz)
    nlinarith

/-- Step 1c: compressed ground-state variational energy bound. -/
private lemma step1_variational_energy
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (K_tot Q_tot Qp V : Matrix (α × β) (α × β) ℂ)
    (ω : α × β → ℂ) (E₀ Δ₀ C_V Λ_cut : ℝ)
    (hK_psd : K_tot.PosSemidef)
    (hQ_proj : IsOrthProj Q_tot)
    (hQp_def : Qp = 1 - Q_tot)
    (hQK : Q_tot * K_tot = K_tot * Q_tot)
    (hV_herm : V.IsHermitian)
    (hV_norm : OpNormLe V C_V)
    (hE₀_le : E₀ ≤ C_V)
    (hC_V : 0 ≤ C_V)
    (hΛ : 10 * C_V + 10 * Δ₀ ≤ Λ_cut)
    (hΔ₀ : 0 < Δ₀)
    (hGS : HasUniqueGroundState (K_tot + V) ω E₀ Δ₀)
    (hQp_norm : vecNorm (Qp.mulVec ω) ≤ C_V / (Λ_cut - C_V)) :
    80 / 81 ≤ vecNormSq (Q_tot.mulVec ω) ∧
    vecNormSq (Q_tot.mulVec ω) = 1 - vecNormSq (Qp.mulVec ω) ∧
    (vecInner (Q_tot.mulVec ω) ((Q_tot * (K_tot + V) * Q_tot).mulVec (Q_tot.mulVec ω))).re ≤
      (E₀ + 10 * C_V ^ 2 / Λ_cut) * vecNormSq (Q_tot.mulVec ω) := by
  have hΛ_sub_pos : 0 < Λ_cut - C_V := by linarith
  have hΛ_pos : 0 < Λ_cut := by linarith
  set r : ℝ := C_V / (Λ_cut - C_V)
  have hr_nn : 0 ≤ r := div_nonneg hC_V hΛ_sub_pos.le
  have hr_le : r ≤ 1 / 9 := by dsimp [r]; rw [div_le_iff₀ hΛ_sub_pos]; linarith
  have hQ_Qp : Q_tot * Qp = 0 := by rw [hQp_def, mul_sub, mul_one, hQ_proj.2, sub_self]
  have hQω_sq : vecNormSq (Q_tot.mulVec ω) = 1 - vecNormSq (Qp.mulVec ω) := by
    have hsplit : ω = Q_tot.mulVec ω + Qp.mulVec ω := by
      rw [hQp_def, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have horth : vecInner (Q_tot.mulVec ω) (Qp.mulVec ω) = 0 := by
      rw [vecInner_mulVec_left, hQ_proj.1.eq, Matrix.mulVec_mulVec, hQ_Qp, Matrix.zero_mulVec]
      simp [vecInner]
    have hsum : vecNormSq ω = vecNormSq (Q_tot.mulVec ω) + vecNormSq (Qp.mulVec ω) := by
      conv_lhs => rw [hsplit]
      rw [vecNormSq_add, horth]; simp
    linarith [hGS.unit]
  have hQp_sq_le : vecNormSq (Qp.mulVec ω) ≤ r ^ 2 := by
    rw [← vecNorm_sq]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) hQp_norm 2
  have hQω_sq_ge : 80 / 81 ≤ vecNormSq (Q_tot.mulVec ω) := by
    have : r ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
    linarith
  refine ⟨hQω_sq_ge, hQω_sq, ?_⟩
  have hH_comp_eq : vecInner (Q_tot.mulVec ω) ((Q_tot * (K_tot + V) * Q_tot).mulVec (Q_tot.mulVec ω)) =
      vecInner (Q_tot.mulVec ω) ((K_tot + V).mulVec (Q_tot.mulVec ω)) := by
    rw [vecInner_sandwich Q_tot (K_tot + V) hQ_proj.1, Matrix.mulVec_mulVec, hQ_proj.2]
  rw [hH_comp_eq]
  have hQω_energy : (vecInner (Q_tot.mulVec ω) ((K_tot + V).mulVec (Q_tot.mulVec ω))).re ≤
      E₀ + 2 * C_V * r + C_V * r ^ 2 := by
    have hsplit : ω = Q_tot.mulVec ω + Qp.mulVec ω := by
      rw [hQp_def, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have hE₀_exp : E₀ = (vecInner ω ((K_tot + V).mulVec ω)).re := by
      rw [hGS.eig, vecInner_smul_right, vecInner_self, hGS.unit]; simp
    have hcross_K : vecInner (Q_tot.mulVec ω) (K_tot.mulVec (Qp.mulVec ω)) = 0 := by
      rw [vecInner_mulVec_left, hQ_proj.1.eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hQK, Matrix.mul_assoc, hQ_Qp, Matrix.mul_zero, Matrix.zero_mulVec]
      simp [vecInner]
    have hcross_K2 : vecInner (Qp.mulVec ω) (K_tot.mulVec (Q_tot.mulVec ω)) = 0 := by
      have h1 := congr_arg star hcross_K
      rw [vecInner_conj_symm, vecInner_mulVec_left, hK_psd.isHermitian.eq, star_zero] at h1
      exact h1
    have hexp_all : (vecInner ω ((K_tot + V).mulVec ω)).re =
        (vecInner (Q_tot.mulVec ω) ((K_tot + V).mulVec (Q_tot.mulVec ω))).re +
        (vecInner (Qp.mulVec ω) (K_tot.mulVec (Qp.mulVec ω))).re +
        (vecInner (Qp.mulVec ω) (V.mulVec (Qp.mulVec ω))).re +
        2 * (vecInner (Q_tot.mulVec ω) (V.mulVec (Qp.mulVec ω))).re := by
      conv_lhs => rw [hsplit]
      rw [Matrix.mulVec_add, vecInner_add_left, vecInner_add_right, vecInner_add_right]
      have h1 : vecInner (Q_tot.mulVec ω) ((K_tot + V).mulVec (Qp.mulVec ω)) =
          vecInner (Q_tot.mulVec ω) (V.mulVec (Qp.mulVec ω)) := by
        rw [Matrix.add_mulVec, vecInner_add_right, hcross_K, zero_add]
      have h2 : vecInner (Qp.mulVec ω) ((K_tot + V).mulVec (Q_tot.mulVec ω)) =
          star (vecInner (Q_tot.mulVec ω) (V.mulVec (Qp.mulVec ω))) := by
        rw [Matrix.add_mulVec, vecInner_add_right, hcross_K2, zero_add,
            ← vecInner_conj_symm, vecInner_mulVec_left, hV_herm.eq]
      have h3 : vecInner (Qp.mulVec ω) ((K_tot + V).mulVec (Qp.mulVec ω)) =
          vecInner (Qp.mulVec ω) (K_tot.mulVec (Qp.mulVec ω)) +
          vecInner (Qp.mulVec ω) (V.mulVec (Qp.mulVec ω)) := by
        rw [Matrix.add_mulVec, vecInner_add_right]
      rw [h1, h2, h3]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have hKnn : 0 ≤ (vecInner (Qp.mulVec ω) (K_tot.mulVec (Qp.mulVec ω))).re :=
      posSemidef_quad_nonneg hK_psd _
    have hV_qq : |(vecInner (Qp.mulVec ω) (V.mulVec (Qp.mulVec ω))).re| ≤ C_V * r ^ 2 := by
      have h1 := Complex.abs_re_le_norm (vecInner (Qp.mulVec ω) (V.mulVec (Qp.mulVec ω)))
      have h2 := opNormLe_quad hV_norm (Qp.mulVec ω) (Qp.mulVec ω)
      have h3 : vecNorm (Qp.mulVec ω) * vecNorm (Qp.mulVec ω) ≤ r ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ (vecNorm_nonneg _) hQp_norm 2
      nlinarith
    have hV_cross : |(vecInner (Q_tot.mulVec ω) (V.mulVec (Qp.mulVec ω))).re| ≤ C_V * r := by
      have h1 := Complex.abs_re_le_norm (vecInner (Q_tot.mulVec ω) (V.mulVec (Qp.mulVec ω)))
      have h2 := opNormLe_quad hV_norm (Q_tot.mulVec ω) (Qp.mulVec ω)
      have hQ1 : vecNorm (Q_tot.mulVec ω) ≤ 1 := by
        unfold vecNorm
        have hle := isOrthProj_mulVec_normSq_le hQ_proj ω
        rw [hGS.unit] at hle
        exact Real.sqrt_le_one.mpr hle
      have hprod : vecNorm (Q_tot.mulVec ω) * vecNorm (Qp.mulVec ω) ≤ r := by
        calc vecNorm (Q_tot.mulVec ω) * vecNorm (Qp.mulVec ω)
            ≤ 1 * r := mul_le_mul hQ1 hQp_norm (vecNorm_nonneg _) zero_le_one
          _ = r := one_mul r
      have h3 : C_V * vecNorm (Q_tot.mulVec ω) * vecNorm (Qp.mulVec ω) ≤ C_V * r := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hC_V
      linarith
    linarith [(abs_le.mp hV_qq).1, (abs_le.mp hV_cross).1]
  have hCVr : C_V * r ≤ (10 / 9 : ℝ) * (C_V ^ 2 / Λ_cut) := by
    dsimp [r]
    have hL : C_V * (C_V / (Λ_cut - C_V)) = C_V ^ 2 / (Λ_cut - C_V) := by ring
    have hR : (10 / 9 : ℝ) * (C_V ^ 2 / Λ_cut) = (10 * C_V ^ 2) / (9 * Λ_cut) := by ring
    rw [hL, hR, div_le_div_iff₀ hΛ_sub_pos (by positivity : 0 < 9 * Λ_cut)]
    nlinarith [sq_nonneg C_V]
  have hCVr2 : C_V * r ^ 2 ≤ (1 / 9 : ℝ) * (C_V * r) := by
    have : C_V * r ^ 2 = r * (C_V * r) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hr_le (mul_nonneg hC_V hr_nn)
  have hE₀r2 : E₀ * vecNormSq (Qp.mulVec ω) ≤ C_V * r ^ 2 := by
    have h2 : E₀ * vecNormSq (Qp.mulVec ω) ≤ C_V * vecNormSq (Qp.mulVec ω) :=
      mul_le_mul_of_nonneg_right hE₀_le (vecNormSq_nonneg _)
    exact le_trans h2 (mul_le_mul_of_nonneg_left hQp_sq_le hC_V)
  have h1 : (E₀ + 10 * C_V ^ 2 / Λ_cut) * vecNormSq (Q_tot.mulVec ω) =
      E₀ - E₀ * vecNormSq (Qp.mulVec ω) + (10 * C_V ^ 2 / Λ_cut) * vecNormSq (Q_tot.mulVec ω) := by
    rw [hQω_sq]; ring
  have h2 : (80 / 81 : ℝ) * (10 * C_V ^ 2 / Λ_cut) ≤
      (10 * C_V ^ 2 / Λ_cut) * vecNormSq (Q_tot.mulVec ω) := by
    have hnn : 0 ≤ 10 * C_V ^ 2 / Λ_cut := by positivity
    nlinarith
  have h3 : (2 + 2 / 9 : ℝ) * ((10 / 9 : ℝ) * (C_V ^ 2 / Λ_cut)) ≤ (80 / 81 : ℝ) * (10 * C_V ^ 2 / Λ_cut) := by
    have hnn : 0 ≤ C_V ^ 2 / Λ_cut := by positivity
    have hconst : (2 + 2 / 9 : ℝ) * (10 / 9 : ℝ) ≤ (80 / 81 : ℝ) * 10 := by norm_num
    have hL : (2 + 2 / 9 : ℝ) * ((10 / 9 : ℝ) * (C_V ^ 2 / Λ_cut)) =
        ((2 + 2 / 9 : ℝ) * (10 / 9 : ℝ)) * (C_V ^ 2 / Λ_cut) := by ring
    have hR : (80 / 81 : ℝ) * (10 * C_V ^ 2 / Λ_cut) =
        ((80 / 81 : ℝ) * 10) * (C_V ^ 2 / Λ_cut) := by ring
    rw [hL, hR]; exact mul_le_mul_of_nonneg_right hconst hnn
  have h4 : 2 * C_V * r + C_V * r ^ 2 + C_V * r ^ 2 ≤ (2 + 2 / 9 : ℝ) * ((10 / 9 : ℝ) * (C_V ^ 2 / Λ_cut)) := by
    linarith
  linarith

theorem thm_2_2_step1_compression_proof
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
  dsimp only
  set K_tot : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ K
  set H_tot : Matrix (α × β) (α × β) ℂ := K_tot + V
  set Q_tot : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ Q
  set Qp : Matrix (α × β) (α × β) ℂ := 1 - Q_tot
  set H_comp : Matrix (α × β) (α × β) ℂ := Q_tot * H_tot * Q_tot
  have hQ_tot_proj : IsOrthProj Q_tot := kronecker_one_isOrthProj hQ_proj
  have hQp_proj : IsOrthProj Qp := isOrthProj_sub_one hQ_tot_proj
  have hK_tot_psd : K_tot.PosSemidef := kronecker_one_posSemidef hK_psd
  have hQK_tot : Q_tot * K_tot = K_tot * Q_tot := by
    dsimp [Q_tot, K_tot]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, hQK]
  have hQpK_tot : Qp * K_tot = K_tot * Qp := by
    dsimp [Qp]
    rw [sub_mul, mul_sub, one_mul, mul_one, hQK_tot]
  have hQp_eq_kron : Qp = (1 : Matrix α α ℂ) ⊗ₖ (1 - Q) := by
    dsimp [Qp, Q_tot]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hK_tot_hi : MatrixLe ((Λ_cut : ℂ) • Qp) (Qp * K_tot * Qp) := by
    have h1 := kronecker_one_matrixLe (α := α) hK_hi
    have hL : (1 : Matrix α α ℂ) ⊗ₖ ((Λ_cut : ℂ) • (1 - Q)) = (Λ_cut : ℂ) • Qp := by
      rw [hQp_eq_kron]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.kroneckerMap_apply]; ring
    have hR : (1 : Matrix α α ℂ) ⊗ₖ ((1 - Q) * K * (1 - Q)) = Qp * K_tot * Qp := by
      rw [hQp_eq_kron]
      dsimp [K_tot]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul]
    rwa [hL, hR] at h1
  have hQ_Qp : Q_tot * Qp = 0 := by dsimp [Qp]; rw [mul_sub, mul_one, hQ_tot_proj.2, sub_self]
  have hQp_Q : Qp * Q_tot = 0 := by dsimp [Qp]; rw [sub_mul, one_mul, hQ_tot_proj.2, sub_self]
  have hΛ_sub_pos : 0 < Λ_cut - C_V := by linarith
  have hΛ_pos : 0 < Λ_cut := by linarith
  obtain ⟨hE₀_ge, hE₀_le⟩ := step1_energy_bounds K V ω E₀ Δ₀ C_V hK_psd hK_zero hV_norm hΔ₀ hGS
  have hQp_norm := step1_discarded_norm K_tot Qp V ω E₀ Δ₀ C_V Λ_cut
    hK_tot_psd.isHermitian hQp_proj hQpK_tot hK_tot_hi hV_norm hE₀_le hC_V hΛ_sub_pos hGS
  obtain ⟨hQω_sq_ge, hQω_sq, hQω_var⟩ := step1_variational_energy K_tot Q_tot Qp V ω E₀ Δ₀ C_V Λ_cut
    hK_tot_psd hQ_tot_proj rfl hQK_tot hV_herm hV_norm hE₀_le hC_V hΛ hΔ₀ hGS hQp_norm
  refine ⟨hQp_norm, ?_⟩
  have hQω_norm_pos : 0 < vecNorm (Q_tot.mulVec ω) := by
    unfold vecNorm; exact Real.sqrt_pos.mpr (by linarith)
  let ωhat : α × β → ℂ := ((vecNorm (Q_tot.mulVec ω) : ℂ)⁻¹) • (Q_tot.mulVec ω)
  have hωhat_unit : vecNormSq ωhat = 1 := by
    dsimp [ωhat]
    rw [vecNormSq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hQω_norm_pos.le,
        ← vecNorm_sq (Q_tot.mulVec ω), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hQω_norm_pos.ne')]
  have hωhat_in : Q_tot.mulVec ωhat = ωhat := by
    dsimp [ωhat]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQ_tot_proj.2]
  have hQω_eq : Q_tot.mulVec ω = (vecNorm (Q_tot.mulVec ω) : ℂ) • ωhat := by
    change Q_tot.mulVec ω = (vecNorm (Q_tot.mulVec ω) : ℂ) • ((vecNorm (Q_tot.mulVec ω) : ℂ)⁻¹ • (Q_tot.mulVec ω))
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hQω_norm_pos.ne'), one_smul]
  have hωhat_energy : (vecInner ωhat (H_comp.mulVec ωhat)).re ≤ E₀ + 10 * C_V ^ 2 / Λ_cut := by
    have hscale : (vecInner ωhat (H_comp.mulVec ωhat)).re =
        (vecInner (Q_tot.mulVec ω) (H_comp.mulVec (Q_tot.mulVec ω))).re / vecNormSq (Q_tot.mulVec ω) := by
      dsimp only [ωhat]
      rw [Matrix.mulVec_smul, vecInner_smul_left, vecInner_smul_right,
          Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hmul : (vecNorm (Q_tot.mulVec ω) : ℂ)⁻¹ *
          ((vecNorm (Q_tot.mulVec ω) : ℂ)⁻¹ *
            vecInner (Q_tot.mulVec ω) (H_comp.mulVec (Q_tot.mulVec ω))) =
          ((vecNormSq (Q_tot.mulVec ω) : ℝ)⁻¹ : ℂ) *
            vecInner (Q_tot.mulVec ω) (H_comp.mulVec (Q_tot.mulVec ω)) := by
        rw [← vecNorm_sq (Q_tot.mulVec ω), sq]; push_cast; ring
      rw [hmul, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, inv_mul_eq_div]
    rw [hscale, div_le_iff₀ (by linarith : 0 < vecNormSq (Q_tot.mulVec ω))]
    exact hQω_var
  let G_ext : Matrix (α × β) (α × β) ℂ := H_comp + ((E₀ + 2 * Δ₀ : ℝ) : ℂ) • Qp
  have hH_comp_herm : H_comp.IsHermitian := by
    dsimp [H_comp]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hQ_tot_proj.1.eq, hGS.h_herm.eq, Matrix.mul_assoc]
  have hG_ext_herm : G_ext.IsHermitian := by
    refine hH_comp_herm.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQp_proj.1.eq]
  have hG_ext_gap : ∀ x : α × β → ℂ, vecInner ωhat x = 0 →
      (E₀ + Δ₀) * vecNormSq x ≤ (vecInner x (G_ext.mulVec x)).re := by
    intro x hx
    let xin := Q_tot.mulVec x
    let xout := Qp.mulVec x
    have hsplit : x = xin + xout := by
      dsimp [xin, xout, Qp]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have horth_io : vecInner xin xout = 0 := by
      dsimp [xin, xout]
      rw [vecInner_mulVec_left, hQ_tot_proj.1.eq, Matrix.mulVec_mulVec, hQ_Qp, Matrix.zero_mulVec]
      simp [vecInner]
    have hnorm_split : vecNormSq x = vecNormSq xin + vecNormSq xout := by
      conv_lhs => rw [hsplit]
      rw [vecNormSq_add, horth_io]; simp
    have hxin_orth_ω : vecInner ω xin = 0 := by
      dsimp [xin]
      have h1 : vecInner ω (Q_tot.mulVec x) = vecInner (Q_tot.mulVec ω) x := by
        rw [vecInner_mulVec_left, hQ_tot_proj.1.eq]
      rw [h1, hQω_eq, vecInner_smul_left, hx, mul_zero]
    have hG_eval : (vecInner x (G_ext.mulVec x)).re =
        (vecInner xin (H_tot.mulVec xin)).re + (E₀ + 2 * Δ₀) * vecNormSq xout := by
      dsimp only [G_ext, H_comp]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecInner_add_right, vecInner_smul_right,
          Complex.add_re]
      have h1 : vecInner x ((Q_tot * H_tot * Q_tot).mulVec x) = vecInner xin (H_tot.mulVec xin) :=
        vecInner_sandwich Q_tot H_tot hQ_tot_proj.1 x x
      have h2 : ((E₀ + 2 * Δ₀ : ℝ) : ℂ) * vecInner x (Qp.mulVec x) =
          (((E₀ + 2 * Δ₀) * vecNormSq xout : ℝ) : ℂ) := by
        have hq : vecInner x (Qp.mulVec x) = (vecNormSq xout : ℂ) := by
          dsimp [xout]
          rw [← vecInner_self (Qp.mulVec x), vecInner_mulVec_left, hQp_proj.1.eq,
              Matrix.mulVec_mulVec, hQp_proj.2]
        rw [hq]; push_cast; ring
      rw [h1, h2, Complex.ofReal_re]
    have hxin_ge := hasUniqueGroundState_quad_orth hGS xin hxin_orth_ω
    rw [hG_eval, hnorm_split]
    have hnn := vecNormSq_nonneg xout
    nlinarith
  have hωhat_Gext : (vecInner ωhat (G_ext.mulVec ωhat)).re ≤ E₀ + 10 * C_V ^ 2 / Λ_cut := by
    have hQp_ωhat : Qp.mulVec ωhat = 0 := by
      dsimp [Qp]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, hωhat_in, sub_self]
    dsimp [G_ext]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hQp_ωhat, smul_zero, add_zero]
    exact hωhat_energy
  have hμβ : E₀ + 10 * C_V ^ 2 / Λ_cut < E₀ + Δ₀ := by
    have h1 : 10 * C_V ^ 2 / Λ_cut ≤ Δ₀ / 4 := by rw [div_le_iff₀ hΛ_pos]; linarith
    linarith
  obtain ⟨ω_comp, E_comp, hGext_gs, hEcomp_le, _, hEcomp_overlap⟩ :=
    hermitian_ground_state_of_gap hG_ext_herm ωhat hωhat_unit
      (E₀ + 10 * C_V ^ 2 / Λ_cut) (E₀ + Δ₀) hωhat_Gext hG_ext_gap hμβ
  have hωcomp_in : Q_tot.mulVec ω_comp = ω_comp := by
    have hQp_comm : Qp * G_ext = ((E₀ + 2 * Δ₀ : ℝ) : ℂ) • Qp := by
      dsimp [G_ext, H_comp]
      rw [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQp_Q, zero_mul, zero_mul, zero_add,
          Matrix.mul_smul, hQp_proj.2]
    have heig_Qp : ((E₀ + 2 * Δ₀ : ℝ) : ℂ) • (Qp.mulVec ω_comp) = (E_comp : ℂ) • (Qp.mulVec ω_comp) := by
      have h1 : Qp.mulVec (G_ext.mulVec ω_comp) = (E_comp : ℂ) • (Qp.mulVec ω_comp) := by
        rw [hGext_gs.eig, Matrix.mulVec_smul]
      rw [Matrix.mulVec_mulVec, hQp_comm, Matrix.smul_mulVec] at h1
      exact h1
    have hdiff_ne : ((E₀ + 2 * Δ₀ - E_comp : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : E₀ + 2 * Δ₀ - E_comp ≠ 0)
    have hzero : Qp.mulVec ω_comp = 0 := by
      have h1 : ((E₀ + 2 * Δ₀ - E_comp : ℝ) : ℂ) • (Qp.mulVec ω_comp) = 0 := by
        rw [Complex.ofReal_sub, sub_smul, heig_Qp, sub_self]
      exact (smul_eq_zero.mp h1).resolve_left hdiff_ne
    dsimp [Qp] at hzero
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hHcomp_eig : H_comp.mulVec ω_comp = (E_comp : ℂ) • ω_comp := by
    have hQp0 : Qp.mulVec ω_comp = 0 := by
      dsimp [Qp]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, hωcomp_in, sub_self]
    have h := hGext_gs.eig
    dsimp [G_ext] at h
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hQp0, smul_zero, add_zero] at h
    exact h
  have hE₀_le_Ecomp : E₀ ≤ E_comp := by
    have h1 : E_comp = (vecInner ω_comp (H_tot.mulVec ω_comp)).re := by
      have h2 : vecInner ω_comp (H_comp.mulVec ω_comp) = (E_comp : ℂ) := by
        rw [hHcomp_eig, vecInner_smul_right, vecInner_self, hGext_gs.unit]; simp
      have h3 : vecInner ω_comp (H_comp.mulVec ω_comp) = vecInner ω_comp (H_tot.mulVec ω_comp) := by
        dsimp [H_comp]
        rw [vecInner_sandwich Q_tot H_tot hQ_tot_proj.1, hωcomp_in]
      rw [h3] at h2
      simpa using congr_arg Complex.re h2.symm
    have hge := hasUniqueGroundState_quad_ge hGS hΔ₀.le ω_comp
    rw [hGext_gs.unit, mul_one] at hge
    linarith
  have hGap_ge : (3 / 4 : ℝ) * Δ₀ ≤ (E₀ + Δ₀) - E_comp := by
    have h1 : 10 * C_V ^ 2 / Λ_cut ≤ Δ₀ / 4 := by rw [div_le_iff₀ hΛ_pos]; linarith
    linarith
  refine ⟨ω_comp, E_comp, hGext_gs.unit, hωcomp_in, hHcomp_eig, hE₀_le_Ecomp, hEcomp_le, ?_, ?_⟩
  · intro x hx_in hx_orth
    have hQp_x : Qp.mulVec x = 0 := by
      dsimp [Qp]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx_in, sub_self]
    have hGext_x : G_ext.mulVec x = H_comp.mulVec x := by
      dsimp [G_ext]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, hQp_x, smul_zero, add_zero]
    have hq := hasUniqueGroundState_quad_orth hGext_gs x hx_orth
    rw [hGext_x] at hq
    have hnn := vecNormSq_nonneg x
    nlinarith
  · have hinner_eq : vecInner ω_comp ω = (vecNorm (Q_tot.mulVec ω) : ℂ) * vecInner ω_comp ωhat := by
      have h1 : vecInner ω_comp ω = vecInner ω_comp (Q_tot.mulVec ω) := by
        conv_lhs => rw [← hωcomp_in]
        rw [vecInner_mulVec_left, hQ_tot_proj.1.eq]
      calc vecInner ω_comp ω = vecInner ω_comp (Q_tot.mulVec ω) := h1
        _ = vecInner ω_comp ((vecNorm (Q_tot.mulVec ω) : ℂ) • ωhat) := congr_arg (vecInner ω_comp) hQω_eq
        _ = (vecNorm (Q_tot.mulVec ω) : ℂ) * vecInner ω_comp ωhat := vecInner_smul_right _ _ _
    have hnorm_sq_eq : 1 - ‖vecInner ω_comp ω‖ ^ 2 =
        vecNormSq (Q_tot.mulVec ω) * (1 - ‖vecInner ω_comp ωhat‖ ^ 2) +
        vecNormSq (Qp.mulVec ω) := by
      rw [hinner_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hQω_norm_pos.le,
          mul_pow, vecNorm_sq]
      linarith
    have hnn_ov : 0 ≤ 1 - ‖vecInner ω_comp ωhat‖ ^ 2 := by
      have hcs := vecInner_cauchy_schwarz_sq ω_comp ωhat
      rw [hGext_gs.unit, hωhat_unit, mul_one] at hcs
      linarith
    have h1_le : 1 - ‖vecInner ω_comp ωhat‖ ^ 2 ≤ 40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut) := by
      have h_ov : (3 / 4 : ℝ) * Δ₀ * (1 - ‖vecInner ω_comp ωhat‖ ^ 2) ≤ 10 * C_V ^ 2 / Λ_cut := by
        have h1 : (3 / 4 : ℝ) * Δ₀ * (1 - ‖vecInner ω_comp ωhat‖ ^ 2) ≤
            ((E₀ + Δ₀) - E_comp) * (1 - ‖vecInner ω_comp ωhat‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hGap_ge hnn_ov
        linarith
      have hden_pos : 0 < 3 * Δ₀ * Λ_cut := by positivity
      rw [le_div_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right h_ov hΛ_pos.le
      have hsimp : 10 * C_V ^ 2 / Λ_cut * Λ_cut = 10 * C_V ^ 2 := div_mul_cancel₀ _ hΛ_pos.ne'
      rw [hsimp] at hmul
      linarith
    have hQω_le1 : vecNormSq (Q_tot.mulVec ω) ≤ 1 := by
      linarith [vecNormSq_nonneg (Qp.mulVec ω)]
    set r : ℝ := C_V / (Λ_cut - C_V)
    have hr_nn : 0 ≤ r := div_nonneg hC_V hΛ_sub_pos.le
    have hQp_sq_le : vecNormSq (Qp.mulVec ω) ≤ r ^ 2 := by
      rw [← vecNorm_sq]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) hQp_norm 2
    have htot_le : 1 - ‖vecInner ω_comp ω‖ ^ 2 ≤
        40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut) + r ^ 2 := by
      rw [hnorm_sq_eq]
      have hprod : vecNormSq (Q_tot.mulVec ω) * (1 - ‖vecInner ω_comp ωhat‖ ^ 2) ≤
          1 - ‖vecInner ω_comp ωhat‖ ^ 2 := by nlinarith
      linarith
    have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
      intro a b ha hb
      have h1 : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
        have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
        linarith
      exact le_of_sq_le_sq h1 (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
    have hfrac_nn : 0 ≤ 40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut) := by positivity
    unfold pureTraceDist
    calc Real.sqrt (1 - ‖vecInner ω_comp ω‖ ^ 2)
        ≤ Real.sqrt (40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut) + r ^ 2) := Real.sqrt_le_sqrt htot_le
      _ ≤ Real.sqrt (40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut)) + Real.sqrt (r ^ 2) :=
          hsqrt_add _ _ hfrac_nn (sq_nonneg r)
      _ = Real.sqrt (40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut)) + r := by rw [Real.sqrt_sq hr_nn]
      _ ≤ Real.sqrt (40 * C_V ^ 2 / (3 * Δ₀ * Λ_cut)) + 2 * C_V / (Λ_cut - C_V) := by
          have hr2 : 2 * C_V / (Λ_cut - C_V) = 2 * r := by dsimp [r]; ring
          linarith

end QuantumStorageAreaLaw
