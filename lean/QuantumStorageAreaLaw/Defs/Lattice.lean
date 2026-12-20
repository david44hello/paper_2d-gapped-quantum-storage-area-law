-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.NatAbs

/-!
# Two-dimensional square-grid and periodic-torus lattice geometry

Defines the two ambient geometries of the paper — the open $L \times L$ square grid
$\{0, \dots, L-1\}^2$ and the periodic torus $(\mathbb{Z}/L\mathbb{Z})^2$ — together with
the nearest-neighbor graph metric $d_\Lambda$, the sup-norm metric $\operatorname{dist}_\infty$,
edge boundaries $\partial_\Lambda A$, open-grid padding edges, axis-parallel intervals/squares,
and the two-color checkerboard partition of Section 4.
-/

@[expose] public section

namespace QuantumStorageAreaLaw

/-- The two 2D lattice geometries treated in the paper: open square grid or periodic torus. -/
inductive Geometry where
  | openGrid
  | torus
  deriving DecidableEq, Repr

/-- A site of the $L \times L$ square grid or periodic torus. -/
abbrev Site (L : ℕ) := Fin L × Fin L

/-- One-dimensional coordinate distance on the open interval $\{0,\dots,L-1\}$ or
the cyclic group $\mathbb{Z}/L\mathbb{Z}$. -/
def coordDist (geom : Geometry) (L : ℕ) (a b : Fin L) : ℕ :=
  let d := Int.natAbs ((a.val : ℤ) - (b.val : ℤ))
  match geom with
  | .openGrid => d
  | .torus => min d (L - d)

/-- Nearest-neighbor graph metric $d_\Lambda$ on the open grid or periodic torus. -/
def distL1 (geom : Geometry) (L : ℕ) (x y : Site L) : ℕ :=
  coordDist geom L x.1 y.1 + coordDist geom L x.2 y.2

/-- Sup-norm metric $\operatorname{dist}_\infty$ on the open grid or periodic torus. -/
def distInf (geom : Geometry) (L : ℕ) (x y : Site L) : ℕ :=
  max (coordDist geom L x.1 y.1) (coordDist geom L x.2 y.2)

/-- Graph-diameter bound $\operatorname{diam}_{d_\Lambda}(X) \le \rho$. -/
def DiamLe (geom : Geometry) (L ρ : ℕ) (X : Finset (Site L)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, distL1 geom L x y ≤ ρ

/-- Cardinality of the edge boundary $\partial_\Lambda A = \{\{x,y\} \in E(\Lambda) :
x \in A,\, y \in \Lambda \setminus A\}$. -/
def edgeBoundaryCard (geom : Geometry) (L : ℕ) (A : Finset (Site L)) : ℕ :=
  ((A ×ˢ Aᶜ).filter (fun p => distL1 geom L p.1 p.2 = 1)).card

/-- Number of edges of $\mathbb{Z}^2$ joining $A \subseteq \{0,\dots,L-1\}^2$ to
$\mathbb{Z}^2 \setminus \{0,\dots,L-1\}^2$ (the four faces of the open square). -/
def openGridPaddingEdges (L : ℕ) (A : Finset (Site L)) : ℕ :=
  (A.filter (fun x => x.1.val = 0)).card +
  (A.filter (fun x => x.1.val + 1 = L)).card +
  (A.filter (fun x => x.2.val = 0)).card +
  (A.filter (fun x => x.2.val + 1 = L)).card

/-- Ambient planar perimeter $|\partial_{\mathbb{Z}^2} A|$ on the open grid (including edges
into the padded exterior) and $|\partial_\Lambda A|$ on the periodic torus. -/
def ambBoundaryCard (geom : Geometry) (L : ℕ) (A : Finset (Site L)) : ℕ :=
  match geom with
  | .openGrid => edgeBoundaryCard .openGrid L A + openGridPaddingEdges L A
  | .torus => edgeBoundaryCard .torus L A

/-- A one-dimensional interval of length $R$ in $\{0,\dots,L-1\}$ (open grid) or
cyclic interval of length $R$ in $\mathbb{Z}/L\mathbb{Z}$ (torus). -/
def IsInterval (geom : Geometry) (L R : ℕ) (I : Finset (Fin L)) : Prop :=
  match geom with
  | .openGrid =>
      ∃ a : ℕ, a + R ≤ L ∧
        I = Finset.univ.filter (fun x : Fin L => a ≤ x.val ∧ x.val < a + R)
  | .torus =>
      ∃ a : ℕ, R ≤ L ∧
        I = Finset.univ.filter (fun x : Fin L => ∃ k < R, x.val = (a + k) % L)

/-- An $R \times R$ square $I_1 \times I_2 \subseteq \Lambda$. -/
def IsSquare (geom : Geometry) (L R : ℕ) (Q : Finset (Site L)) : Prop :=
  ∃ I₁ I₂ : Finset (Fin L),
    IsInterval geom L R I₁ ∧ IsInterval geom L R I₂ ∧ Q = I₁ ×ˢ I₂

/-- An axis-parallel rectangle $I_1 \times I_2 \subseteq \Lambda$ with side lengths
$R_1, R_2 \le s$. -/
def IsRectBounded (geom : Geometry) (L s : ℕ) (Q : Finset (Site L)) : Prop :=
  ∃ R₁ R₂ : ℕ, 1 ≤ R₁ ∧ R₁ ≤ s ∧ 1 ≤ R₂ ∧ R₂ ≤ s ∧
    ∃ I₁ I₂ : Finset (Fin L),
      IsInterval geom L R₁ I₁ ∧ IsInterval geom L R₂ I₂ ∧ Q = I₁ ×ˢ I₂

/-- Closed sup-norm ball of radius $r$ around a site $c \in \Lambda$. -/
def supBall (geom : Geometry) (L : ℕ) (c : Site L) (r : ℕ) : Finset (Site L) :=
  Finset.univ.filter (fun x => distInf geom L x c ≤ r)

/-- Distance from a site $x$ to a finite set $S$ is at least $r$ in the sup-norm metric. -/
def SetDistInfGe (geom : Geometry) (L : ℕ) (x : Site L) (S : Finset (Site L)) (r : ℕ) : Prop :=
  ∀ y ∈ S, r ≤ distInf geom L x y

/-- Distance between two finite subsets is at least $r$ in the graph metric $d_\Lambda$. -/
def SetsDistL1Ge (geom : Geometry) (L : ℕ) (S₁ S₂ : Finset (Site L)) (r : ℕ) : Prop :=
  ∀ x ∈ S₁, ∀ y ∈ S₂, r ≤ distL1 geom L x y

/-- Distance from $x$ to the four corners of a coordinate rectangle
$[a_0, a_1] \times [b_0, b_1] \subseteq \Lambda$, truncated at $\ell$. -/
def cornerTruncDist (geom : Geometry) (L l : ℕ) (a₀ a₁ b₀ b₁ : Fin L) (x : Site L) : ℕ :=
  min l (min (min (distInf geom L x (a₀, b₀)) (distInf geom L x (a₀, b₁)))
             (min (distInf geom L x (a₁, b₀)) (distInf geom L x (a₁, b₁))))

/-- A 1D partition of $\{0,\dots,L-1\}$ into $k$ consecutive non-wrapping intervals of
lengths in $[\ell, 2\ell]$, with even $k$ on the torus. -/
structure IntervalPartition (geom : Geometry) (L l : ℕ) where
  k : ℕ
  k_pos : 0 < k
  even_torus : geom = .torus → k % 2 = 0
  starts : Fin k → ℕ
  lens : Fin k → ℕ
  start_zero : starts ⟨0, k_pos⟩ = 0
  step : ∀ (i : ℕ) (hi : i + 1 < k),
    starts ⟨i + 1, hi⟩ = starts ⟨i, Nat.lt_of_succ_lt hi⟩ + lens ⟨i, Nat.lt_of_succ_lt hi⟩
  total : starts ⟨k - 1, Nat.sub_lt k_pos Nat.zero_lt_one⟩ +
          lens ⟨k - 1, Nat.sub_lt k_pos Nat.zero_lt_one⟩ = L
  len_ge : ∀ i : Fin k, l ≤ lens i
  len_le : ∀ i : Fin k, lens i ≤ 2 * l

/-- Sites in the $i$-th coordinate interval of an `IntervalPartition`. -/
def IntervalPartition.interval {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) (i : Fin P.k) : Finset (Fin L) :=
  Finset.univ.filter (fun x : Fin L => P.starts i ≤ x.val ∧ x.val < P.starts i + P.lens i)

/-- The $(a, b)$ checkerboard cell $\bar{X}_{a,b} = I_a \times I_b$. -/
def IntervalPartition.cell {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) (a b : Fin P.k) : Finset (Site L) :=
  P.interval a ×ˢ P.interval b

/-- The four corner sites $V_{\bar{X}}$ of cell $(a, b)$. -/
def IntervalPartition.cellCorners {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) (a b : Fin P.k) : Finset (Site L) :=
  Finset.univ.filter (fun x : Site L =>
    (x.1.val = P.starts a ∨ x.1.val + 1 = P.starts a + P.lens a) ∧
    (x.2.val = P.starts b ∨ x.2.val + 1 = P.starts b + P.lens b))

/-- The union of all corner sites across all cells of the checkerboard. -/
def IntervalPartition.allCorners {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) : Finset (Site L) :=
  Finset.univ.biUnion (fun ab : Fin P.k × Fin P.k => P.cellCorners ab.1 ab.2)

/-- The corner-buffer set $T = \{x \in \Lambda : \operatorname{dist}_\infty(x, \bigcup V_{\bar{X}}) \le s_*\}$. -/
def IntervalPartition.cornerBuffer {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) (sStar : ℕ) : Finset (Site L) :=
  Finset.univ.filter (fun x : Site L => ∃ v ∈ P.allCorners, distInf geom L x v ≤ sStar)

/-- Whether cell $(a, b)$ is black ($a + b$ even) or white ($a + b$ odd). -/
def cellIsBlack {k : ℕ} (a b : Fin k) : Bool :=
  (a.val + b.val) % 2 == 0

/-- Truncated corner distance $d(x) = \min(\ell, \operatorname{dist}_\infty(x, V_{\bar{X}}))$
for a site $x$ in cell $(a, b)$. -/
def IntervalPartition.cellCornerDist {geom : Geometry} {L l : ℕ}
    (P : IntervalPartition geom L l) (a b : Fin P.k) (x : Site L) : ℕ :=
  (P.cellCorners a b).fold min l (fun v => distInf geom L x v)

/-- Occupancy indicator of a site $(i, j) \in \mathbb{Z}^2$ in a subset $A \subseteq \{0,\dots,L-1\}^2$. -/
def openGridMem (L : ℕ) (A : Finset (Site L)) (i j : ℤ) : Bool :=
  if 0 ≤ i then
    if 0 ≤ j then
      if hiL : i.toNat < L then
        if hjL : j.toNat < L then
          decide ((⟨i.toNat, hiL⟩, ⟨j.toNat, hjL⟩) ∈ A)
        else false
      else false
    else false
  else false

/-- Number of dual boundary edges separating occupied and unoccupied unit squares incident
to the dual lattice vertex $(i, j) \in \{0,\dots,L\}^2$. -/
def dualVertexDeg (L : ℕ) (A : Finset (Site L)) (i j : Fin (L + 1)) : ℕ :=
  let ne := openGridMem L A (i.val : ℤ) (j.val : ℤ)
  let nw := openGridMem L A ((i.val : ℤ) - 1) (j.val : ℤ)
  let se := openGridMem L A (i.val : ℤ) ((j.val : ℤ) - 1)
  let sw := openGridMem L A ((i.val : ℤ) - 1) ((j.val : ℤ) - 1)
  (if ne ≠ nw then 1 else 0) + (if se ≠ sw then 1 else 0) +
  (if ne ≠ se then 1 else 0) + (if nw ≠ sw then 1 else 0)

end QuantumStorageAreaLaw
