-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.QuantumSpin

/-!
# Quantum entropy interface and explicit analytic input hypotheses

Bundles standard finite-dimensional von Neumann entropy properties (nonnegativity,
empty subsystem, purity, dimension bound, pairwise-disjoint strong subadditivity,
maximally mixed reference entropy, and frame concavity/mixing) together with the three
explicit named analytic input hypotheses corresponding to the paper's dynamical and
multiscale estimates:
- `AngularDecouplingInput` (Condition (I1) / Theorem 3.3 angular separation);
- `AFWContinuityInput` (Alicki--Fannes--Winter conditional-entropy continuity);
- `AllStatesAnalyticInput` (Section 5 cross-commutation Lemma 5.2, quasi-adiabatic
  parallel transport Lemma 5.7, and local area law Corollary 3.4).
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

/-- A subsystem of $\Lambda \cup F$: physical sites $A \subseteq \Lambda$ plus an optional
reference register $F$. -/
abbrev Subsys (Λ : Type*) := Finset Λ × Bool

/-- Complement of a subsystem in $\Lambda \cup F$. -/
def subsysCompl {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (X : Subsys Λ) : Subsys Λ :=
  (X.1ᶜ, !X.2)

/-- Union of two subsystems in $\Lambda \cup F$. -/
def subsysUnion {Λ : Type*} [DecidableEq Λ] (X Y : Subsys Λ) : Subsys Λ :=
  (X.1 ∪ Y.1, X.2 || Y.2)

/-- Disjointness of two subsystems in $\Lambda \cup F$. -/
def subsysDisjoint {Λ : Type*} (X Y : Subsys Λ) : Prop :=
  Disjoint X.1 Y.1 ∧ ¬(X.2 = true ∧ Y.2 = true)

/-- Mutual information $I(X : Y) = S(X) + S(Y) - S(X \cup Y)$. -/
def mutualInfo {Λ : Type*} [DecidableEq Λ] (S : Subsys Λ → ℝ) (X Y : Subsys Λ) : ℝ :=
  S X + S Y - S (subsysUnion X Y)

/-- Conditional mutual information $I(X : Y \mid Z) = S(X \cup Z) + S(Y \cup Z) - S(Z) - S(X \cup Y \cup Z)$. -/
def condMutualInfo {Λ : Type*} [DecidableEq Λ] (S : Subsys Λ → ℝ)
    (X Y Z : Subsys Λ) : ℝ :=
  S (subsysUnion X Z) + S (subsysUnion Y Z) - S Z - S (subsysUnion (subsysUnion X Y) Z)

/-- Standard properties of von Neumann entanglement entropy on pure states of
$\mathcal{H}_\Lambda \otimes \mathcal{H}_F$ (with local dimension $q$ and reference dimension $D$). -/
structure QuantumEntropyLaws (q : ℕ) where
  /-- Entanglement entropy $S_\psi(X)$ of subsystem $X \subseteq \Lambda \cup F$ in pure state $\psi$. -/
  S : ∀ {L D : ℕ}, (Config (Site L) q × Fin D → ℂ) → Subsys (Site L) → ℝ
  nonneg : ∀ {L D : ℕ} (ψ : Config (Site L) q × Fin D → ℂ) (X : Subsys (Site L)),
    vecNormSq ψ = 1 → 0 ≤ S ψ X
  empty : ∀ {L D : ℕ} (ψ : Config (Site L) q × Fin D → ℂ),
    vecNormSq ψ = 1 → S ψ (∅, false) = 0
  purity : ∀ {L D : ℕ} (ψ : Config (Site L) q × Fin D → ℂ) (X : Subsys (Site L)),
    vecNormSq ψ = 1 → S ψ X = S ψ (subsysCompl X)
  dim_bound : ∀ {L D : ℕ} (ψ : Config (Site L) q × Fin D → ℂ) (A : Finset (Site L)),
    vecNormSq ψ = 1 → S ψ (A, false) ≤ (A.card : ℝ) * Real.log (q : ℝ)
  ssa : ∀ {L D : ℕ} (ψ : Config (Site L) q × Fin D → ℂ) (X Y Z : Subsys (Site L)),
    vecNormSq ψ = 1 →
    subsysDisjoint X Y → subsysDisjoint X Z → subsysDisjoint Y Z →
    S ψ Z + S ψ (subsysUnion (subsysUnion X Y) Z) ≤ S ψ (subsysUnion X Z) + S ψ (subsysUnion Y Z)
  ref_max_mixed : ∀ {L D : ℕ}, 1 ≤ D →
      ∀ (V : Matrix (Config (Site L) q) (Fin D) ℂ) (P : SpinOp (Site L) q),
    RangeIsometry V P → S (purifiedState V) (∅, true) = Real.log (D : ℝ)
  /-- Concavity and mixing bound for pure states in a frame: if
  $\frac{1}{m}\sum_{i=1}^m |w_i\rangle\langle w_i| \ge c |v\rangle\langle v|$ with $c > 0$,
  then $c\, S_v(A) \le \log m + \frac{1}{m}\sum_{i=1}^m S_{w_i}(A)$. -/
  frame_concavity : ∀ {L m : ℕ}, 1 ≤ m → ∀ (c : ℝ), 0 < c →
      ∀ (v : Config (Site L) q → ℂ) (w : Fin m → Config (Site L) q → ℂ) (A : Finset (Site L)),
    vecNormSq v = 1 →
    (∀ i, vecNormSq (w i) = 1) →
    MatrixLe ((c : ℂ) • ketBra v v) (((m : ℂ)⁻¹) • ∑ i : Fin m, ketBra (w i) (w i)) →
    c * S (fun p : Config (Site L) q × Fin 1 => v p.1) (A, false) ≤
      Real.log (m : ℝ) + ((m : ℝ)⁻¹) * ∑ i : Fin m,
        S (fun p : Config (Site L) q × Fin 1 => w i p.1) (A, false)

/-- Condition (I1) (Section 4.4 / Theorem 3.3): constant-tip-erosion angular decoupling
for a checkerboard rectangle cell $\bar{X} = \mathtt{Part.cell}\,a\,b$ with its four
corners $\mathtt{Part.cellCorners}\,a\,b$, for the unique ground state of a locally
finite-range Hamiltonian of effective strength $J_{\mathrm{eff}}$ pinned outside $N_X$. -/
structure AngularDecouplingInput (q ρ : ℕ) (J_eff γ₀ κ₀ : ℝ) (ent : QuantumEntropyLaws q) where
  cPatch : ℕ
  cPatch_ge : 1000 ≤ cPatch
  lStar : ℕ
  sStar : ℕ
  lStar_gt : sStar < lStar
  sStar_pos : 1 ≤ sStar
  cAng : ℝ
  cAng_nonneg : 0 ≤ cAng
  decouple :
    ∀ {geom : Geometry} {L D l : ℕ}
      (H : AdmissibleHam geom L q ρ J_eff)
      (Part : IntervalPartition geom L l) (a b : Fin Part.k)
      (Q : Finset (Site L))
      (K : Matrix (Config {z : Site L // z ∉ Q} q × Fin D)
                  (Config {z : Site L // z ∉ Q} q × Fin D) ℂ)
      (ω : Config (Site L) q × Fin D → ℂ) (E₀ : ℝ)
      (X Y_phys : Finset (Site L)) (center : Site L),
      lStar ≤ l →
      (geom = .torus → 2 * cPatch * l + 4 < L) →
      (supBall geom L center (cPatch * l) ⊆ Q) →
      (∀ x ∈ Part.cell a b, distInf geom L x center ≤ l) →
      X ⊆ Part.cell a b →
      Disjoint X Y_phys →
      (∀ y : Site L, (∀ x ∈ Part.cell a b, 6 * l < distInf geom L x y) → y ∈ Y_phys) →
      K.IsHermitian →
      OpNormLe K κ₀ →
      HasUniqueGroundState (H.toMatrix ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + embedExtOp Q K) ω E₀ γ₀ →
      (∀ x ∈ X, ∀ y ∈ Y_phys,
        max sStar (Part.cellCornerDist a b x) ≤ 2 * distInf geom L x y) →
      mutualInfo (ent.S ω) (X, false) (Y_phys, true) ≤ cAng

/-- Alicki--Fannes--Winter conditional-entropy continuity bound (`AFW16` Lemma 2)
applied to disjoint subsystems of pure states on $\mathcal{H}_\Lambda \otimes \mathcal{H}_F$. -/
structure AFWContinuityInput (q : ℕ) (ent : QuantumEntropyLaws q) : Prop where
  cond_cont_phys :
    ∀ {L D : ℕ} (ω ω' : Config (Site L) q × Fin D → ℂ)
      (X : Finset (Site L)) (V : Subsys (Site L)) (δ : ℝ),
      vecNormSq ω = 1 → vecNormSq ω' = 1 →
      Disjoint X V.1 →
      0 ≤ δ → δ ≤ 1 → pureTraceDist ω ω' ≤ δ →
      |(ent.S ω (subsysUnion (X, false) V) - ent.S ω V) -
       (ent.S ω' (subsysUnion (X, false) V) - ent.S ω' V)| ≤
        2 * δ * ((X.card : ℝ) * Real.log (q : ℝ)) +
        (1 + δ) * binaryEntropy (δ / (1 + δ))
  cond_cont_ref :
    ∀ {L D : ℕ}, 1 ≤ D → ∀ (ω ω' : Config (Site L) q × Fin D → ℂ)
      (V : Subsys (Site L)) (δ : ℝ),
      vecNormSq ω = 1 → vecNormSq ω' = 1 →
      V.2 = false →
      0 ≤ δ → δ ≤ 1 → pureTraceDist ω ω' ≤ δ →
      |(ent.S ω (subsysUnion (∅, true) V) - ent.S ω V) -
       (ent.S ω' (subsysUnion (∅, true) V) - ent.S ω' V)| ≤
        2 * δ * Real.log (D : ℝ) +
        (1 + δ) * binaryEntropy (δ / (1 + δ))

/-- Explicit analytic inputs for Section 5 (Theorem 1.3 all-states area law):
cross-commutation (Lemma 5.2), quasi-adiabatic parallel transport (Lemma 5.7),
and the local-patch area law (Corollary 3.4), with chart/area constants parameterized
by the pinning scale $\tau_0 \in (0, 1/4]$ and $B$ restricted to axis-parallel rectangles
of side lengths $\le 2 s$. -/
structure AllStatesAnalyticInput (q ρ : ℕ) (J Δ : ℝ) (g : ℕ) (ent : QuantumEntropyLaws q) where
  -- Cross-commutation decay constants (Lemma 5.2, from AL26 Lemma 4.1-4.2)
  C₁ : ℝ
  c₁ : ℝ
  C₁_pos : 0 < C₁
  c₁_pos : 0 < c₁
  cross_comm :
    ∀ {geom : Geometry} {L m : ℕ} {E₀ w : ℝ}
      (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
      (D₁ D₂ : Finset (Site L)) (r : ℕ)
      (O₁ : SpinOp D₁ q) (O₂ : SpinOp D₂ q),
      HasGappedBand H.toMatrix P E₀ w Δ m →
      0 ≤ w → w ≤ Δ / 4 →
      SetsDistL1Ge geom L D₁ D₂ r →
      O₁.IsHermitian → OpNormLe O₁ 1 →
      O₂.IsHermitian → OpNormLe O₂ 1 →
      OpNormLe ((P * embedOp D₁ O₁ * P) * (P * embedOp D₂ O₂ * P) -
                (P * embedOp D₂ O₂ * P) * (P * embedOp D₁ O₁ * P))
        (C₁ * (min D₁.card D₂.card : ℝ) * Real.exp (-c₁ * Real.sqrt (r : ℝ)))
  -- Quasi-adiabatic parallel transport constants (Lemma 5.7, BMNS12 + AFW16)
  C_W : ℝ
  C_W_pos : 0 < C_W
  C₃ : ℝ
  C₃_nonneg : 0 ≤ C₃
  transport :
    ∀ {geom : Geometry} {L m s : ℕ} {E₀ w τ₀ : ℝ}
      (H : AdmissibleHam geom L q ρ J) (P : SpinOp (Site L) q)
      (Z B : Finset (Site L))
      (E_ext : SpinOp {z : Site L // z ∉ Z} q)
      (u : Config (Site L) q → ℂ) (E_u : ℝ),
      HasGappedBand H.toMatrix P E₀ w Δ m →
      0 < τ₀ → τ₀ ≤ 1 / 4 →
      0 ≤ w → w ≤ (τ₀ * Δ) / 4 →
      IsOrthProj E_ext →
      (∀ x ∈ B, ∀ y, y ∉ Z → 20 * s ≤ distL1 geom L x y) →
      B.card ≤ 4 * s ^ 2 →
      HasUniqueGroundState (H.toMatrix - (τ₀ * Δ : ℂ) • embedComplOp Z E_ext) u E_u (τ₀ * Δ / 2) →
      ∃ w_vec : Config (Site L) q → ℂ,
        vecNormSq w_vec = 1 ∧
        P.mulVec w_vec = w_vec ∧
        vecNorm (w_vec - u) ≤ (4 / 3 : ℝ) * C_W * τ₀ ∧
        ∀ A' : Finset (Site L), A' ⊆ B →
          |ent.S (fun p : Config (Site L) q × Fin 1 => w_vec p.1) (A', false) -
           ent.S (fun p : Config (Site L) q × Fin 1 => u p.1) (A', false)| ≤ C₃
  -- Local area law constants (Corollary 3.4, parameterized by pinning scale τ₀ ∈ (0, 1/4])
  cPatch : ℝ → ℕ
  cPatch_ge : ∀ τ₀, 0 < τ₀ → τ₀ ≤ 1 / 4 → 1000 ≤ cPatch τ₀
  sMin : ℝ → ℕ
  sMin_pos : ∀ τ₀, 0 < τ₀ → τ₀ ≤ 1 / 4 → 1 ≤ sMin τ₀
  C_loc : ℝ → ℝ
  C_loc_nonneg : ∀ τ₀, 0 < τ₀ → τ₀ ≤ 1 / 4 → 0 ≤ C_loc τ₀
  local_area :
    ∀ {geom : Geometry} {L s : ℕ} {τ₀ E_u : ℝ}
      (H : AdmissibleHam geom L q ρ J)
      (B Z : Finset (Site L)) (cB : Site L)
      (E_ext : SpinOp {z : Site L // z ∉ Z} q)
      (u : Config (Site L) q → ℂ),
      0 < τ₀ → τ₀ ≤ 1 / 4 →
      sMin τ₀ ≤ s →
      (geom = .torus → 4 * cPatch τ₀ * s + 4 < L) →
      IsRectBounded geom L (2 * s) B →
      (∀ x ∈ B, distInf geom L x cB ≤ s) →
      supBall geom L cB (2 * cPatch τ₀ * s) ⊆ Z →
      IsOrthProj E_ext →
      HasUniqueGroundState (H.toMatrix - (τ₀ * Δ : ℂ) • embedComplOp Z E_ext) u E_u (τ₀ * Δ / 2) →
      ∀ A' : Finset (Site L), A' ⊆ B →
        ent.S (fun p : Config (Site L) q × Fin 1 => u p.1) (A', false) ≤
          C_loc τ₀ * (ambBoundaryCard geom L A' : ℝ)

end QuantumStorageAreaLaw
