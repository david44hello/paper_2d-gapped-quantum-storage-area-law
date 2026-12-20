-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumStorageAreaLaw.Defs.Lattice

/-! Translated square partitions, clipped at the four faces of the grid. -/

@[expose] public section
namespace QuantumStorageAreaLaw.Tiles

abbrev Index := ℕ × ℕ

def tile {L : ℕ} (s j : ℕ) (x : Site L) : Index :=
  ((x.1.val + j) / s, (x.2.val + j) / s)

def tiles (L s j : ℕ) : Finset Index :=
  Finset.univ.image (tile (L := L) s j)

def piece {L : ℕ} (A : Finset (Site L)) (s j : ℕ) (i : Index) : Finset (Site L) :=
  A.filter (fun x => tile s j x = i)

def box (L s j : ℕ) (i : Index) : Finset (Site L) :=
  piece Finset.univ s j i

def per {L : ℕ} (A : Finset (Site L)) : ℕ := ambBoundaryCard .openGrid L A

end QuantumStorageAreaLaw.Tiles
