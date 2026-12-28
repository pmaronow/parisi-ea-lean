module
public import Parisi.Model.Public

@[expose] public section
namespace Parisi

def lengthFirstDistanceStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    (xi P = ⊤ ∧
      ∀ z : Lattice d, 0 < latticeDist 0 z → variance p / 6 < corrSq (infinite P) 0 z) ∨
    ∃ z : Lattice d, 0 < latticeDist 0 z ∧ corrSq (infinite P) 0 z ≤ variance p / 6 ∧
      xi P = (latticeDist 0 z : WithTop ℕ) ∧
      ∀ w : Lattice d, 0 < latticeDist 0 w → corrSq (infinite P) 0 w ≤ variance p / 6 →
        latticeDist 0 z ≤ latticeDist 0 w

def lengthEmptyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    (∀ z : Lattice d, 0 < latticeDist 0 z → variance p / 6 < corrSq (infinite P) 0 z) →
      xi P = ⊤ ∧ ((xi P).map Nat.cast : WithTop ℝ) = ⊤ ∧ logRatio P = ⊤

def lengthLogComparisonStatement : Prop :=
  ∀ d : Dim, 1 < d → ∀ x : WithTop ℕ, (0 : WithTop ℕ) < x → ∀ a : ℝ,
    ((scale d a : ℝ) < (x.map Nat.cast : WithTop ℝ)) ↔
      (a : WithTop ℝ) < x.map (fun n : ℕ => Real.log n / logScale d)

def lengthLogIffStatement : Prop :=
  ∀ (p : Parameters) (d : Dim), 1 < d → ∀ (P : Periodic p d) (a : ℝ),
    ((scale d a : ℝ) < ((xi P).map Nat.cast : WithTop ℝ)) ↔
      (a : WithTop ℝ) < logRatio P

end Parisi
