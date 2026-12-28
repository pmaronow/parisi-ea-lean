module
public import Parisi.Spatial.Iteration
public import Parisi.Spatial.Path

@[expose] public section
noncomputable section
open Filter Set
namespace Parisi.Spatial

variable {d : Dim} {L : Side}

def AdmissibleTest (n v R : ℕ) (F : Test d L) : Prop :=
  UnitTest F ∧ ∃ Z : Finset (Torus d L), Z.card ≤ v ∧
    (∀ x ∈ Z, radius x ≤ R) ∧ AtSites n Z F

def discrepancy (p : Parameters) (B : Finset (Torus d L)) (n v R : ℕ) : ℝ :=
  sSup {e | ∃ F : Test d L, AdmissibleTest n v R F ∧
    e = |expect p .original B F - expect p .auxiliary B F|}

def discrepancyFacts (p : Parameters) (B : Finset (Torus d L)) : Prop :=
  ∀ n v R : ℕ,
    (∀ F : Test d L, AdmissibleTest n v R F →
      |expect p .original B F - expect p .auxiliary B F| ≤ discrepancy p B n v R) ∧
    0 ≤ discrepancy p B n v R ∧ discrepancy p B n v R ≤ 2 ∧
    (∀ n' v' R', n ≤ n' → v ≤ v' → R ≤ R' →
      discrepancy p B n v R ≤ discrepancy p B n' v' R')

def gSum (p : Parameters) (d : Dim) (L : Side) : ℝ :=
  g p d L .original + g p d L .auxiliary

def comparisonRHS (p : Parameters) (c : ℕ) (D weight : ℝ) (m n v R : ℕ)
    (B : Finset (Torus d L)) : ℝ :=
  budget d D m * weight * gSum p d L + Real.rpow d.val (D - (m:ℝ)/2) +
    Real.rpow d.val (-1 + D/m) *
      discrepancy p B (enlarge c m n) (enlarge c m v) (growRadius c m R)

def recursionFacts (p : Parameters) (c : ℕ) (D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (m n v R : ℕ) (B : Finset (Torus d L)), nearPins B → extended d A m B.card n v R →
    (∀ (N : Node d L) (F : Form d L) (r : Torus d L), pinInput B N F r A m n v R →
      |N.pin p .original B F - N.pin p .auxiliary B F| ≤
        comparisonRHS p c D (eta d) m n v R B) ∧
    (∀ (m₀ n₀ : ℕ) (W : Finset (Torus d L)), n ≤ m₀ → v ≤ n₀ →
      (starBudget m₀ n₀:ℝ) ≤ Real.rpow (Real.log d.val) (9/20:ℝ) →
      starFootprint m₀ n₀ B W → referenceBound p m₀ B W (smallError d) →
      discrepancy p B n v R ≤ comparisonRHS p c D 1 m n v R B)

def rounds (a : ℝ) (d : Dim) : ℕ :=
  ⌈(a+1) * Real.rpow (Real.log d.val) (1/20:ℝ)⌉₊

def order (a : ℝ) (d : Dim) : ℕ := 2 * rounds a d + 2

def countAt (c m j : ℕ) : ℕ := 2 + j*c*m^3

def radiusAt (c m : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 => growRadius c m (radiusAt c m j)

def scheduleOK (a : ℝ) (c A : ℕ) (d : Dim) : Prop :=
  let m := order a d
  let b := starBudget (A*m^4) (A*m^4)
  momentRange d m ∧ 2*A*m^4 < d.val ∧ b ≤ 8*A^2*m^8 ∧
  (b:ℝ) ≤ Real.rpow (Real.log d.val) (9/20:ℝ) ∧
  (∀ j ≤ rounds a d + 1, countAt c m j ≤ A*m^4 ∧
    extended d (8*A^2) m b (countAt c m j) (countAt c m j) (radiusAt c m j))

def scalarBounds (a D : ℝ) (d : Dim) : Prop :=
  let p := rounds a d
  let m := order a d
  let r := Real.rpow d.val (-1+D/m)
  (∀ (g' : ℝ) (f : ℕ → ℝ), 0 ≤ g' → f (p+1) ≤ 2 →
    (∀ j ∈ Finset.Icc 1 p, f j ≤ budget d D m * g' +
      Real.rpow d.val (D - (m:ℝ)/2) + r * f (j+1)) →
    f 1 ≤ 2 * budget d D m * g' + Real.rpow d.val (D+2-p)) ∧
  (∀ x : ℝ, 0 ≤ x →
    x ≤ budget d D m * (eta d + (d.val:ℝ)⁻¹) * x + Real.rpow d.val (D-p) →
      x ≤ (scale d a)⁻¹)

def coherence (p : Parameters) (a : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (x z : Torus d L) (i j : ℕ), i ≠ j →
    average (finite p d L) (fun σ =>
      ((window (neighbors x) σ i j).val - (window (neighbors z) σ i j).val)^2)
      ≤ 4 * eta d ^ 2 + lengthSq (z-x) * g p d L .original ∧
    4 * eta d ^ 2 + lengthSq (z-x) * g p d L .original ≤
      4 * eta d ^ 2 + lengthSq (z-x) * (scale d a)⁻¹ ∧
    lengthSq (z-x) ≤ (torusDist x z : ℝ)^2

end Parisi.Spatial
