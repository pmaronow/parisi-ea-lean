module
public import Parisi.Spatial.Spectrum

@[expose] public section
namespace Parisi
open Spatial

def SmAdjointStatement : Prop :=
  ∀ (d : Dim) (L : Side) (P K : Mat d L), (∀ y z, K y z = K z y) →
    ∀ s x : Torus d L,
      mul P (fun z y => K z y - K (z + s) y) x =
        act K (fun z => P x z - P x (z - s))

def SmShiftSquaresStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (s : Torus d L),
    sizeSq (fun z => v z - v (z - s)) ≤ 4 * sizeSq v

def SmRowStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L →
    (∀ x y : Torus d L, torusDist x y = torusDist y x) →
    ∀ s : Torus d L, RowBound
      (mul (high d L) (fun x y => torusK d L x y - torusK d L (x+s) y))
      (2 * Real.sqrt (rho d L))

end Parisi
