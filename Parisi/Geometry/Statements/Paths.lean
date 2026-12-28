module
public import Parisi.Core.Limits

@[expose] public section
namespace Parisi

def geoLaws {V : Type} (D : V → V → ℕ) : Prop :=
  (∀ x y, D x y = 0 ↔ x = y) ∧ (∀ x y, D x y = D y x) ∧
    ∀ x y z, D x z ≤ D x y + D y z

def geoDescent {V : Type} (D : V → V → ℕ) : Prop :=
  ∀ x y, x ≠ y → ∃ z, D x z = 1 ∧ D z y + 1 = D x y

def geoSum (d : Dim) {R : Type} (c : R → R → ℕ) (x y : Axis d → R) : ℕ :=
  ∑ i, c (x i) (y i)

def GeoConsStatement : Prop :=
  ∀ (V : Type) (D : V → V → ℕ) (x z y : V) (n : ℕ),
    D x z = 1 → shortSteps D z y n → shortSteps D x y (n + 1)

def GeoWalkInductionStatement : Prop :=
  ∀ (V : Type) (D : V → V → ℕ),
    (∀ x y, D x y = 0 ↔ x = y) → geoDescent D →
    (∀ (x z y : V) (n : ℕ), D x z = 1 → shortSteps D z y n → shortSteps D x y (n + 1)) →
    ∀ x y, shortSteps D x y (D x y)

def GeoUpdateUnitStatement : Prop :=
  ∀ (d : Dim) (R : Type) (c : R → R → ℕ), (∀ r, c r r = 0) →
    ∀ (x : Axis d → R) (i : Axis d) (a : R), c (x i) a = 1 →
      geoSum d c x (Function.update x i a) = 1

def GeoUpdateRemainingStatement : Prop :=
  ∀ (d : Dim) (R : Type) (c : R → R → ℕ) (x y : Axis d → R) (i : Axis d) (a : R),
    c a (y i) + 1 = c (x i) (y i) →
      geoSum d c (Function.update x i a) y + 1 = geoSum d c x y

def GeoProductLawsStatement : Prop :=
  ∀ (d : Dim) (R : Type) (c : R → R → ℕ), geoLaws c → geoLaws (geoSum d c)

def GeoProductDescentStatement : Prop :=
  ∀ (d : Dim) (R : Type) (c : R → R → ℕ),
    (∀ r, c r r = 0) → geoDescent c → geoDescent (geoSum d c)

def GeoGraphByDescentStatement : Prop :=
  ∀ (V : Type) (D : V → V → ℕ), geoLaws D → geoDescent D → GraphDistance D

def GeoProductGraphStatement : Prop :=
  ∀ (d : Dim) (R : Type) (c : R → R → ℕ),
    geoLaws c → geoDescent c → GraphDistance (geoSum d c)

end Parisi
