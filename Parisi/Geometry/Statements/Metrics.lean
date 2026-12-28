module
public import Parisi.Geometry.Statements.Incidence
public import Parisi.Geometry.Statements.Paths
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section
namespace Parisi

def GeoIntLawsStatement : Prop :=
  geoLaws (fun a b : ℤ => (a - b).natAbs)

def GeoIntDescentStatement : Prop :=
  geoDescent (fun a b : ℤ => (a - b).natAbs)

def GeoLiftCostStatement : Prop :=
  ∀ (L : Side) (a b : ZMod L.val),
    geoCost L a b = (a - b).valMinAbs.natAbs

def GeoLiftBoundStatement : Prop :=
  ∀ (L : Side) (a b : ZMod L.val) (m : ℤ), a - b = (m : ZMod L.val) →
    geoCost L a b ≤ m.natAbs

def GeoCyclicLawsStatement : Prop :=
  ∀ L : Side, geoLaws (geoCost L)

def GeoCastStepStatement : Prop :=
  ∀ L : Side,
    (∀ (u v : ZMod L.val) (n : ℤ), u - v = (n : ZMod L.val) → geoCost L u v ≤ n.natAbs) →
    ∀ (a b : ZMod L.val) (m z : ℤ), a - b = (m : ZMod L.val) →
      (m - z).natAbs = 1 → z.natAbs + 1 = geoCost L a b →
        ∃ c, geoCost L a c ≤ 1 ∧ geoCost L c b + 1 ≤ geoCost L a b

def GeoCyclicDescentStatement : Prop :=
  ∀ L : Side, geoDescent (geoCost L)

def GeoLatticeGraphStatement : Prop :=
  ∀ d : Dim, GraphDistance (latticeDist (d := d))

def GeoTorusGraphStatement : Prop :=
  ∀ (d : Dim) (L : Side), GraphDistance (torusDist (d := d) (L := L))

def GeoContractionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Lattice d),
    torusDist (reduceSide L x) (reduceSide L y) ≤ latticeDist x y

def GeoDiameterStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Torus d L), torusDist x y ≤ d.val * (L.val / 2)

def GeoTranslationStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y z : Torus d L),
    torusDist (x + z) (y + z) = torusDist x y

def GeoSignedPermutationStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Axis d)) (b : Axis d → Bool) (x y : Torus d L),
    torusDist (permuteAxes π b x) (permuteAxes π b y) = torusDist x y

def GeoMetricsStatement : Prop :=
  GeoLatticeGraphStatement ∧ GeoTorusGraphStatement ∧ GeoContractionStatement ∧
    GeoTranslationStatement ∧ GeoSignedPermutationStatement ∧ GeoDiameterStatement

end Parisi
