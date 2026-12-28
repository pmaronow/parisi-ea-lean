module
public import Parisi.Core.Base

@[expose] public section
noncomputable section
namespace Parisi

def geoCost (L : Side) (a b : ZMod L.val) : ℕ :=
  min (a - b).val (b - a).val

def geoMove {d : Dim} {L : Side} (x : Torus d L) (s : Bool × Axis d) : Torus d L :=
  if s.1 then x + axis s.2 else x - axis s.2

def GeoUnitFactsStatement : Prop :=
  ∀ L : Side, (1 : ZMod L.val).val = 1 ∧ (-1 : ZMod L.val).val = L.val - 1 ∧
    (1 : ZMod L.val) ≠ 0 ∧ (1 : ZMod L.val) ≠ -1

def GeoCostZeroStatement : Prop :=
  ∀ (L : Side) (a b : ZMod L.val), geoCost L a b = 0 ↔ a = b

def GeoCostOneStatement : Prop :=
  ∀ L : Side, (1 : ZMod L.val).val = 1 → (-1 : ZMod L.val).val = L.val - 1 →
    ∀ a b : ZMod L.val, geoCost L a b = 1 ↔ b = a + 1 ∨ b = a - 1

def GeoOneSupportStatement : Prop :=
  ∀ (d : Dim) (f : Axis d → ℕ), (∑ i, f i) = 1 ↔
    ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0

def GeoMoveCoordinatesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Torus d L),
    (∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → x j = y j) ↔
      ∃ s, geoMove x s = y

def GeoMoveInjectiveStatement : Prop :=
  ∀ (d : Dim) (L : Side), (1 : ZMod L.val) ≠ 0 → (1 : ZMod L.val) ≠ -1 →
    ∀ x : Torus d L, Function.Injective (geoMove x)

def GeoNeighborImageStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L),
    (neighbors x).val = Finset.univ.image (geoMove x)

def GeoBondStepStatement : Prop :=
  ∀ (d : Dim) (L : Side), (∀ x : Torus d L, Function.Injective (geoMove x)) →
    Function.Injective (fun z : Torus d L × Axis d => Sym2.mk z.1 (z.1 + axis z.2))

def GeoStepIffStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Torus d L),
    torusDist x y = 1 ↔ ∃ s, geoMove x s = y

def GeoUniqueStepStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Torus d L),
    torusDist x y = 1 ↔ ∃! s, geoMove x s = y

def GeoDegreeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L), (neighbors x).val.card = 2 * d.val ∧
    ∀ y, y ∈ (neighbors x).val ↔ torusDist x y = 1

def GeoIncidenceStatement : Prop :=
  GeoUniqueStepStatement ∧ GeoDegreeStatement ∧
    ∀ (d : Dim) (L : Side), Fintype.card (Torus d L) = L.val ^ d.val ∧
      Function.Injective (fun z : Torus d L × Axis d => Sym2.mk z.1 (z.1 + axis z.2))

end Parisi
