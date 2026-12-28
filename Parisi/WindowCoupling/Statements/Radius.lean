module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Contracts Main

def wcInRange {d : Dim} {L : Side} (A : Window (Torus d L)) (x : Torus d L)
    (r : ℝ) : Prop :=
  ∀ y z, weightDiff A x y ≠ 0 → weightDiff A x z ≠ 0 → y ≠ z → Near torusDist r y z

def WCSupportWitnessStatement : Prop :=
  ∀ (d : Dim) (L : Side), GraphDistance (torusDist (d := d) (L := L)) →
    ∀ (k : ℕ) (A : Fin k → Window (Torus d L)) (j l : Fin k) (x y : Torus d L),
      x ∈ (A j).val → weightDiff (A l) x y ≠ 0 →
      ∃ i, ∃ u ∈ (A i).val, torusDist u y ≤ 1

def WCTwoStepsStatement : Prop :=
  ∀ (V : Type) (D : V → V → ℕ), GraphDistance D →
    ∀ (r s : ℝ) (u v y z : V), D u y ≤ 1 → D v z ≤ 1 →
      (D u v : ℝ) ≤ r → r + 2 ≤ s → y ≠ z → Near D s y z

def WCRadiusAtStatement : Prop :=
  ∀ (d : Dim) (L : Side), GraphDistance (torusDist (d := d) (L := L)) →
    ∀ (k : ℕ) (A : Fin k → Window (Torus d L)) (j : Fin k) (x : Torus d L),
      x ∈ (A j).val → ∀ r s : ℝ, r + 2 ≤ s →
      (∀ i l, ∀ u ∈ (A i).val, ∀ v ∈ (A l).val, (torusDist u v : ℝ) ≤ r) →
      ∀ l, wcInRange (A l) x s

def WCCommonRadiusStatement : Prop :=
  ScalesStatement → GeometryStatement →
    ∀ {k : ℕ} (hk : 0 < k) (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d)))
      (b : ℝ), 0 < b →
      (∀ᶠ d in atTop, ∀ i j, ∀ y ∈ (A d i).val, ∀ z ∈ (A d j).val,
        (torusDist y z : ℝ) ≤ scale d b) →
      ∃ x : ∀ d, Torus d (L d), (∀ d, x d ∈ (A d ⟨0, hk⟩).val) ∧
        ∀ᶠ d in atTop, ∀ l, wcInRange (A d l) (x d) (scale d (b+1))

end Parisi
