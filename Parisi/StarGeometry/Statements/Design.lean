module
public import Parisi.Core.Interface
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side} {m n : ℕ}

def sgFresh (p : Fin n → Axis d) (q : Fin m → Axis d) : Prop :=
  Function.Injective p ∧ Function.Injective q ∧
    (∀ i, (p i).val ≠ 0) ∧ (∀ j, (q j).val ≠ 0) ∧ ∀ i j, p i ≠ q j

def sgRefs (L : Side) (p : Fin n → Axis d) : Finset (Torus d L) :=
  Finset.univ.image (fun i => axis (p i))

def sgStar (W : Finset (Torus d L)) (q : Fin m → Axis d) (j : Fin m) :
    Finset (Torus d L) :=
  insert (axis (q j)) ((W.image fun w => axis (q j) + w) ∪
    ((Finset.univ.filter fun l => j < l).image fun l => axis (q j) + axis (q l)))

def sgPins (S : Fin m → Finset (Torus d L)) : Finset (Torus d L) :=
  let U := Finset.univ.biUnion S
  insert 0 (insert (unit d L) (U ∪ U.image (fun x => unit d L - x)))

def sgFreshStatement : Prop :=
  ∀ (d : Dim) (m n : ℕ), n+m < d.val →
    ∃ (p : Fin n → Axis d) (q : Fin m → Axis d), sgFresh p q

def sgAxisStatement : Prop :=
  ∀ (d : Dim) (L : Side), (1 : ZMod L.val) ≠ 0 ∧
    Function.Injective (fun i : Axis d => (axis i : Torus d L))

def sgRefCoordsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m n : ℕ) (p : Fin n → Axis d) (q : Fin m → Axis d),
    sgFresh p q → ∀ w ∈ sgRefs L p,
      w ⟨0,d.property⟩ = 0 ∧ (∀ j, w (q j) = 0)

def sgStarCoordsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m n : ℕ) (p : Fin n → Axis d) (q : Fin m → Axis d),
    sgFresh p q → ∀ j, ∀ x ∈ sgStar (sgRefs L p) q j,
      x ⟨0,d.property⟩ = 0 ∧ x (q j) = 1 ∧ ∀ i < j, x (q i) = 0

def sgSeparateStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (q : Fin m → Axis d)
    (S : Fin m → Finset (Torus d L)), (1 : ZMod L.val) ≠ 0 →
    (∀ j, ∀ x ∈ S j, x (q j) = 1 ∧ ∀ i < j, x (q i) = 0) →
    ∀ j l, j ≠ l → Disjoint (S j) (S l)

def sgAvoidStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (q : Fin m → Axis d)
    (S : Fin m → Finset (Torus d L)) (W : Finset (Torus d L)),
    (1 : ZMod L.val) ≠ 0 →
    (∀ w ∈ W, w ≠ 0 ∧ w ⟨0,d.property⟩ = 0 ∧ ∀ j, w (q j) = 0) →
    (∀ j, ∀ x ∈ S j, x ⟨0,d.property⟩ = 0 ∧ x (q j) = 1) →
    Disjoint W (sgPins S)

def sgRefsSizeStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (n : ℕ) (p : Fin n → Axis d),
    Function.Injective (fun i : Axis d => (axis i : Torus d L)) →
    Function.Injective p → (sgRefs L p).card = n ∧
      ∀ x ∈ sgRefs L p, radius x = 1 ∧ x ≠ 0

def sgCutStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (S : Finset (Torus d L)) (z : Torus d L),
    z ∈ S → (∀ x ∈ S, x ≠ z → torusDist z x = 1) → ConnectedBlock S

def sgEdgesStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (m n : ℕ)
    (p : Fin n → Axis d) (q : Fin m → Axis d) (j : Fin m),
    let z : Torus d L := axis (q j)
    let S := sgStar (sgRefs L p) q j
    z ∈ S ∧ (∀ x ∈ S, x ≠ z → torusDist z x = 1) ∧
      (∀ x ∈ S, radius x ≤ 2)

def sgCoverStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L))
    (q : Fin m → Axis d) (j : Fin m), ∀ w ∈ W,
      ∃ x ∈ sgStar W q j, torusDist x w = 1

def sgCrossStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L))
    (q : Fin m → Axis d) (j l : Fin m), j ≠ l →
      ∃ x ∈ sgStar W q j, ∃ y ∈ sgStar W q l, torusDist x y = 1

def sgPinsBasicStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (S : Fin m → Finset (Torus d L)),
    symmetricPins (sgPins S) ∧ 0 ∈ sgPins S ∧ unit d L ∈ sgPins S ∧
    ∀ j, S j ⊆ sgPins S

def sgNearStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (m : ℕ) (S : Fin m → Finset (Torus d L)),
    (∀ j, ∀ x ∈ S j, radius x ≤ 2) → nearPins (sgPins S)

def sgStarSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L))
    (q : Fin m → Axis d) (j : Fin m), (sgStar W q j).card ≤ W.card + m + 1

def sgPinsSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m n : ℕ) (S : Fin m → Finset (Torus d L)),
    (∀ j, (S j).card ≤ n+m+1) → (sgPins S).card ≤ starBudget m n

def sgFootprintStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (m n : ℕ)
    (p : Fin n → Axis d) (q : Fin m → Axis d), sgFresh p q →
      starFootprint m n (sgPins (sgStar (sgRefs L p) q)) (sgRefs L p)

def sgBlocksStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (m n : ℕ)
    (p : Fin n → Axis d) (q : Fin m → Axis d), sgFresh p q →
      let W := sgRefs L p
      let S := sgStar W q
      Disjoint W (sgPins S) →
      ∀ T : Fin m → Finset (Torus d L), (∀ j, T j ⊆ W) → Blocks (sgPins S) S T

def sgDesignStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (m n : ℕ), 1 ≤ m → 1 ≤ n → n+m < d.val →
    ∃ (B W : Finset (Torus d L)) (S : Fin m → Finset (Torus d L)),
      starFootprint m n B W ∧
      ∀ T : Fin m → Finset (Torus d L), (∀ j, T j ⊆ W) → Blocks B S T

end Parisi
