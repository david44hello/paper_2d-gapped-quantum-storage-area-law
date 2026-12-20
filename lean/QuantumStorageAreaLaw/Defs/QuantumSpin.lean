-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumStorageAreaLaw.Defs.Lattice

/-!
# Finite-dimensional quantum spin systems, Hamiltonians, gaps, and decoders

Defines the physical Hilbert space $\mathcal{H}_\Lambda = \bigotimes_{x \in \Lambda} \mathbb{C}^q$
(indexed by spin configurations $\Lambda \to \mathrm{Fin}\, q$), operator support embeddings,
partial traces, admissible finite-range Hamiltonians, isolated gapped lowest energy bands,
exact erasure-correctability, CPTP exterior decoders and entanglement fidelity,
Schatten norms, and spectral compressions.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

open Matrix
open scoped ComplexOrder Kronecker

/-- Spin configurations on a finite set of sites $S$ with local Hilbert space dimension $q$. -/
abbrev Config (S : Type*) (q : ℕ) := S → Fin q

/-- Linear operators on $\mathcal{H}_S = \bigotimes_{x \in S} \mathbb{C}^q$. -/
abbrev SpinOp (S : Type*) (q : ℕ) := Matrix (Config S q) (Config S q) ℂ

/-- Physics-convention Hermitian inner product $\langle u | v \rangle = \sum_i \overline{u_i} v_i$. -/
def vecInner {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ i : α, star (u i) * v i

/-- Squared Euclidean norm $\|v\|^2 = \sum_i |v_i|^2$. -/
noncomputable def vecNormSq {α : Type*} [Fintype α] (v : α → ℂ) : ℝ :=
  ∑ i : α, ‖v i‖ ^ 2

/-- Euclidean norm $\|v\| = \sqrt{\sum_i |v_i|^2}$. -/
noncomputable def vecNorm {α : Type*} [Fintype α] (v : α → ℂ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Operator norm bound $\|A\|_{\mathrm{op}} \le C$ on finite-dimensional $\mathbb{C}^\alpha$. -/
def OpNormLe {α : Type*} [Fintype α] (A : Matrix α α ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : α → ℂ, vecNormSq (A.mulVec v) ≤ C ^ 2 * vecNormSq v

/-- Loewner positive semidefinite order $A \le B$, meaning $B - A \succeq 0$. -/
def MatrixLe {α : Type*} [Fintype α] (A B : Matrix α α ℂ) : Prop :=
  (B - A).PosSemidef

/-- Orthogonal projection $P = P^* = P^2$. -/
def IsOrthProj {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- Rank-one outer product $|u\rangle\langle v|$. -/
def ketBra {α : Type*} (u v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of (fun i j => u i * star (v j))

/-- Squared Frobenius (Hilbert–Schmidt) norm $\|A\|_2^2 = \sum_{i,j} |A_{i,j}|^2$. -/
noncomputable def frobNormSq {α : Type*} [Fintype α] (A : Matrix α α ℂ) : ℝ :=
  ∑ i : α, ∑ j : α, ‖A i j‖ ^ 2

/-- Trace norm $\|X\|_1 = \sum_i |\lambda_i(X)|$ of a Hermitian matrix $X$. -/
noncomputable def hermTraceNorm {α : Type*} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.IsHermitian) : ℝ :=
  ∑ i : α, |hX.eigenvalues i|

/-- For positive semidefinite matrices $S_1, S_2$, the difference $S_1^2 - S_2^2$ is Hermitian. -/
theorem posSemidef_sq_sub_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    {S₁ S₂ : Matrix α α ℂ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (S₁ * S₁ - S₂ * S₂).IsHermitian := by
  have h1 : (S₁ * S₁).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h₁.isHermitian.eq]
  have h2 : (S₂ * S₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h₂.isHermitian.eq]
  exact h1.sub h2

/-- Pure-state trace distance $\tfrac{1}{2}\||u\rangle\langle u| - |v\rangle\langle v|\|_1
= \sqrt{1 - |\langle u|v\rangle|^2}$ for unit vectors $u, v$. -/
noncomputable def pureTraceDist {α : Type*} [Fintype α] (u v : α → ℂ) : ℝ :=
  Real.sqrt (1 - ‖vecInner u v‖ ^ 2)

/-- Merge a configuration on $Q$ with a configuration on $\Lambda \setminus Q$. -/
def mergeCfg {Λ : Type*} [DecidableEq Λ] {q : ℕ} (Q : Finset Λ)
    (cQ : Config Q q) (cE : Config {z : Λ // z ∉ Q} q) : Config Λ q :=
  fun z => if hz : z ∈ Q then cQ ⟨z, hz⟩ else cE ⟨z, hz⟩

/-- Embed an operator $O$ supported on $Q \subseteq \Lambda$ as $O_Q \otimes I_{\Lambda \setminus Q}$. -/
def embedOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ} (Q : Finset Λ)
    (O : SpinOp Q q) : SpinOp Λ q :=
  Matrix.of (fun x y =>
    if ∀ z, z ∉ Q → x z = y z then
      O (fun z => x z.1) (fun z => y z.1)
    else 0)

/-- Predicate that a physical operator $M$ is supported on $Q \subseteq \Lambda$. -/
def OpSupportedOn {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ} (Q : Finset Λ)
    (M : SpinOp Λ q) : Prop :=
  ∃ O : SpinOp Q q, M = embedOp Q O

/-- Embed an operator $E$ supported on $\Lambda \setminus Q$ as $I_Q \otimes E$ on $\mathcal{H}_\Lambda$. -/
def embedComplOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    (Q : Finset Λ) (E : SpinOp {z : Λ // z ∉ Q} q) : SpinOp Λ q :=
  Matrix.of (fun x y =>
    if ∀ z ∈ Q, x z = y z then
      E (fun z => x z.1) (fun z => y z.1)
    else 0)

/-- Embed an operator $E$ on $\mathcal{H}_{\Lambda \setminus Q} \otimes \mathcal{H}_F$ as
$I_Q \otimes E$ on $\mathcal{H}_\Lambda \otimes \mathcal{H}_F$. -/
def embedExtOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ} {F : Type*}
    (Q : Finset Λ)
    (E : Matrix (Config {z : Λ // z ∉ Q} q × F) (Config {z : Λ // z ∉ Q} q × F) ℂ) :
    Matrix (Config Λ q × F) (Config Λ q × F) ℂ :=
  Matrix.of (fun p r =>
    if ∀ z ∈ Q, p.1 z = r.1 z then
      E (fun z => p.1 z.1, p.2) (fun z => r.1 z.1, r.2)
    else 0)

/-- Partial trace $\operatorname{Tr}_Q(M)$ over subsystem $Q \subseteq \Lambda$. -/
def partialTraceSubset {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    (Q : Finset Λ) (M : SpinOp Λ q) : SpinOp {z : Λ // z ∉ Q} q :=
  Matrix.of (fun x' y' => ∑ c : Config Q q, M (mergeCfg Q c x') (mergeCfg Q c y'))

/-- Partial trace over the first factor of a bipartite system $\alpha \times \beta$. -/
def partialTraceLeft {α β : Type*} [Fintype α]
    (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of (fun b₁ b₂ => ∑ a : α, M (a, b₁) (a, b₂))

/-- Partial trace over the second factor of a bipartite system $\alpha \times \beta$. -/
def partialTraceRight {α β : Type*} [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of (fun a₁ a₂ => ∑ b : β, M (a₁, b) (a₂, b))

/-- An admissible finite-range, bounded-strength Hamiltonian on the $L \times L$
open grid or periodic torus: $H = \sum_{X \in I} h_X$ with distinct nonempty supports
of graph diameter $\le \rho$, $h_X = h_X^*$, and $\|h_X\| \le J$. -/
structure AdmissibleHam (geom : Geometry) (L q ρ : ℕ) (J : ℝ) where
  terms : Finset (Finset (Site L))
  termOp : (X : Finset (Site L)) → SpinOp X q
  nonempty : ∀ X ∈ terms, X.Nonempty
  diam_le : ∀ X ∈ terms, DiamLe geom L ρ X
  hermitian : ∀ X ∈ terms, (termOp X).IsHermitian
  norm_le : ∀ X ∈ terms, OpNormLe (termOp X) J

/-- Total Hamiltonian matrix $H = \sum_{X \in I} h_X \otimes I_{\Lambda \setminus X}$. -/
def AdmissibleHam.toMatrix {geom : Geometry} {L q ρ : ℕ} {J : ℝ}
    (H : AdmissibleHam geom L q ρ J) : SpinOp (Site L) q :=
  ∑ X ∈ H.terms, embedOp X (H.termOp X)

/-- Spectral gap $\Delta$ above an isolated lowest energy band of dimension $D$
lying in $[E_0, E_0 + w]$. -/
structure HasGappedBand {α : Type*} [Fintype α] [DecidableEq α]
    (H P : Matrix α α ℂ) (E₀ w Δ : ℝ) (D : ℕ) : Prop where
  rank_pos : 1 ≤ D
  h_herm : H.IsHermitian
  p_proj : IsOrthProj P
  comm : H * P = P * H
  rank_eq : P.trace = (D : ℂ)
  band_lo : MatrixLe ((E₀ : ℂ) • P) (P * H * P)
  band_hi : MatrixLe (P * H * P) (((E₀ + w : ℝ) : ℂ) • P)
  gap_bound : MatrixLe (((E₀ + w + Δ : ℝ) : ℂ) • (1 - P)) ((1 - P) * H * (1 - P))

/-- Unique normalized ground state $\omega$ with ground energy $E_0$ and gap at least $\Delta$. -/
structure HasUniqueGroundState {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) (ω : α → ℂ) (E₀ Δ : ℝ) : Prop where
  h_herm : H.IsHermitian
  unit : vecNormSq ω = 1
  eig : H.mulVec ω = (E₀ : ℂ) • ω
  gap : MatrixLe ((Δ : ℂ) • (1 - ketBra ω ω)) (H - (E₀ : ℂ) • 1)

/-- Exact erasure-correctability (local indistinguishability) on $Q \subseteq \Lambda$:
$P O P \in \mathbb{C} P$ for every operator $O$ supported on $Q$. -/
def IsCorrectable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    (P : SpinOp Λ q) (Q : Finset Λ) : Prop :=
  ∀ O : SpinOp Q q, ∃ c : ℂ, P * embedOp Q O * P = c • P

/-- An isometry $V : \mathbb{C}^D \to \mathcal{H}$ with range $\operatorname{Im} P$. -/
structure RangeIsometry {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    (V : Matrix α (Fin D) ℂ) (P : Matrix α α ℂ) : Prop where
  iso : Vᴴ * V = 1
  range_eq : V * Vᴴ = P

/-- Maximally entangled state $|\Phi\rangle = D^{-1/2} \sum_{\alpha=1}^D |\alpha\rangle|\alpha\rangle_F$. -/
noncomputable def maxEntangled (D : ℕ) : Fin D × Fin D → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (D : ℝ) : ℂ)⁻¹) else 0

/-- Purified code state $|\Psi\rangle = (V \otimes I_F)|\Phi\rangle = D^{-1/2}\sum_\alpha (V|\alpha\rangle)|\alpha\rangle_F$. -/
noncomputable def purifiedState {α : Type*} {D : ℕ} (V : Matrix α (Fin D) ℂ) :
    α × Fin D → ℂ :=
  fun p => ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * V p.1 p.2

/-- A completely positive trace-preserving (CPTP) map $\mathcal{D}: \mathcal{B}(\mathbb{C}^\alpha)
\to \mathcal{B}(\mathbb{C}^\beta)$ given by a finite Kraus representation
$\mathcal{D}(\rho) = \sum_a K_a \rho K_a^*$ with $\sum_a K_a^* K_a = I_\alpha$. -/
structure CPTPMap (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] where
  numKraus : ℕ
  kraus : Fin numKraus → Matrix β α ℂ
  trace_preserving : ∑ a : Fin numKraus, (kraus a)ᴴ * kraus a = 1

/-- Schrödinger action $\mathcal{D}(X) = \sum_a K_a X K_a^*$. -/
def CPTPMap.apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (D : CPTPMap α β) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  ∑ a : Fin D.numKraus, D.kraus a * X * (D.kraus a)ᴴ

/-- Heisenberg dual $\mathcal{D}^\dagger(Y) = \sum_a K_a^* Y K_a$ (unital completely positive). -/
def CPTPMap.dual {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (D : CPTPMap α β) (Y : Matrix β β ℂ) : Matrix α α ℂ :=
  ∑ a : Fin D.numKraus, (D.kraus a)ᴴ * Y * D.kraus a

/-- Action of $\mathcal{D}^\dagger \otimes \mathrm{id}_F$ on $\mathcal{B}(\mathbb{C}^\beta \otimes \mathbb{C}^F)$. -/
def CPTPMap.dualTensorId {α β F : Type*}
    [Fintype α] [Fintype β] [Fintype F] [DecidableEq α] [DecidableEq β] [DecidableEq F]
    (D : CPTPMap α β) (Y : Matrix (β × F) (β × F) ℂ) : Matrix (α × F) (α × F) ℂ :=
  ∑ a : Fin D.numKraus,
    ((D.kraus a)ᴴ ⊗ₖ (1 : Matrix F F ℂ)) * Y * (D.kraus a ⊗ₖ (1 : Matrix F F ℂ))

/-- Action of $\mathcal{D} \otimes \mathrm{id}_F$ on $\mathcal{B}(\mathbb{C}^\alpha \otimes \mathbb{C}^F)$. -/
def CPTPMap.applyTensorId {α β F : Type*}
    [Fintype α] [Fintype β] [Fintype F] [DecidableEq α] [DecidableEq β] [DecidableEq F]
    (D : CPTPMap α β) (X : Matrix (α × F) (α × F) ℂ) : Matrix (β × F) (β × F) ℂ :=
  ∑ a : Fin D.numKraus,
    (D.kraus a ⊗ₖ (1 : Matrix F F ℂ)) * X * ((D.kraus a)ᴴ ⊗ₖ (1 : Matrix F F ℂ))

/-- Approximate exterior pin operator $E = I_Q \otimes (\mathcal{D}_Q^\dagger \otimes \mathrm{id}_F)(|\Phi\rangle\langle\Phi|)$
of Lemma 4.7. -/
noncomputable def approxPinOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (Q : Finset Λ) (dec : CPTPMap (Config {z : Λ // z ∉ Q} q) (Fin D)) :
    Matrix (Config Λ q × Fin D) (Config Λ q × Fin D) ℂ :=
  embedExtOp Q (dec.dualTensorId (ketBra (maxEntangled D) (maxEntangled D)))

/-- Entanglement fidelity $F_e(\mathcal{N}) = \langle \Phi | (\mathcal{N} \otimes \mathrm{id}_F)(|\Phi\rangle\langle\Phi|) | \Phi \rangle$
of a CPTP logical channel $\mathcal{N} : \mathcal{B}(\mathbb{C}^D) \to \mathcal{B}(\mathbb{C}^D)$. -/
noncomputable def channelEntFidelity {D : ℕ} (N : CPTPMap (Fin D) (Fin D)) : ℝ :=
  (vecInner (maxEntangled D)
    ((N.applyTensorId (ketBra (maxEntangled D) (maxEntangled D))).mulVec (maxEntangled D))).re

/-- Entanglement fidelity $F_e(\mathcal{D}_Q) = \langle \Psi | E | \Psi \rangle$ of an exterior
decoder $\mathcal{D}_Q : \mathcal{B}(\mathcal{H}_{\Lambda \setminus Q}) \to \mathcal{B}(\mathbb{C}^D)$. -/
noncomputable def entFidelity {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q D : ℕ}
    (V : Matrix (Config Λ q) (Fin D) ℂ) (Q : Finset Λ)
    (dec : CPTPMap (Config {z : Λ // z ∉ Q} q) (Fin D)) : ℝ :=
  (vecInner (purifiedState V) ((approxPinOp Q dec).mulVec (purifiedState V))).re

/-- The compressed local-operator family $\mathcal{K}(Z) = \{P O P : O = O^* \text{ on } Z, \|O\| \le 1\}$
is $\delta$-commuting: $\|[K, K']\| \le \delta$ for all $K, K' \in \mathcal{K}(Z)$. -/
def IsDeltaCommuting {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    (P : SpinOp Λ q) (Z : Finset Λ) (δ : ℝ) : Prop :=
  ∀ O₁ O₂ : SpinOp Z q,
    O₁.IsHermitian → OpNormLe O₁ 1 →
    O₂.IsHermitian → OpNormLe O₂ 1 →
    let K₁ := P * embedOp Z O₁ * P
    let K₂ := P * embedOp Z O₂ * P
    OpNormLe (K₁ * K₂ - K₂ * K₁) δ

/-- The compressed local-operator set $Z$ is $\delta$-bad: not $\delta$-commuting. -/
def IsDeltaBad {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ}
    (P : SpinOp Λ q) (Z : Finset Λ) (δ : ℝ) : Prop :=
  ¬ IsDeltaCommuting P Z δ

/-- Binary entropy $h_2(x) = -x \log x - (1 - x) \log (1 - x)$ with $0 \log 0 = 0$. -/
noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-- Variable-padding width function $f_s(x) = \sqrt{s \max\{s, d\}}$ of Section 3.3. -/
noncomputable def varPadWidth (s d : ℝ) : ℝ :=
  Real.sqrt (s * max s d)

end QuantumStorageAreaLaw
