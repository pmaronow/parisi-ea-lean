module
public import Parisi.AuxPath.Statements.Density

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial
namespace AuxPath

variable {d : Dim} {L : Side}

def spinLine (H B : Cube d L → ℝ) (j : ℕ) (x : Vec d L) (t : ℝ) : ℝ :=
  backward (fun σ => H σ + t * B σ) 1 j x

def dOne (H B : Cube d L → ℝ) (j : ℕ) (x : Vec d L) : ℝ := deriv (spinLine H B j x) 0

def dTwo (H B : Cube d L → ℝ) (j : ℕ) (x : Vec d L) : ℝ :=
  deriv (deriv (spinLine H B j x)) 0

def sqTest (B : Cube d L → ℝ) : Cube d L → ℝ := fun σ => B σ ^ 2

def varianceAt (H B : Cube d L → ℝ) (j : ℕ) (x : Vec d L) : ℝ :=
  dOne H (sqTest B) j x - dOne H B j x ^ 2

def firstLaw (H : Cube d L → ℝ) (j : ℕ) (x : Vec d L) : Prop :=
  ∃ w : Cube d L → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
    ∀ B, dOne H B j x = ∑ σ, w σ * B σ

def controls (d : Dim) (L : Side) : Prop :=
  ∀ (B : Cube d L → ℝ) (j : ℕ), j ≤ depth d →
    Measurable (fun w : (Cube d L → ℝ) × Vec d L => dOne w.1 B j w.2) ∧
    Measurable (fun w : (Cube d L → ℝ) × Vec d L => dTwo w.1 B j w.2) ∧
    ∀ (b : ℝ), 0 ≤ b → (∀ σ, |B σ| ≤ b) → ∀ H x,
      |dOne H B j x| ≤ b ∧ |dTwo H B j x| ≤ 2 * (j+1 : ℝ) * b^2

def updateRate (H B : Cube d L → ℝ) (j : ℕ) (x : Vec d L) : Prop :=
  let a := m d (j+1)
  dOne H B (j+1) x = step H 1 j x (fun y => dOne H B j (advance 1 x y)) ∧
  dTwo H B (j+1) x + a * dOne H B (j+1) x ^ 2 =
    step H 1 j x (fun y => dTwo H B j (advance 1 x y) + a * dOne H B j (advance 1 x y) ^ 2)

def scalarFacts (d : Dim) (L : Side) : Prop :=
  controls d L ∧
  (∀ (H B : Cube d L → ℝ) (j : ℕ), j ≤ depth d → ∀ x,
    dOne H B j x = walk H 1 j x (fun _ => B)) ∧
  (∀ (H : Cube d L → ℝ) (j : ℕ), j ≤ depth d → ∀ x, firstLaw H j x) ∧
  (∀ (H B : Cube d L → ℝ) x, dTwo H B 0 x = varianceAt H B 0 x) ∧
  (∀ (H B : Cube d L → ℝ) (j : ℕ), j < depth d → ∀ x, updateRate H B j x) ∧
  (∀ (H B : Cube d L → ℝ) (j : ℕ), j ≤ depth d → ∀ x,
    0 ≤ varianceAt H B j x ∧ m d j * varianceAt H B j x ≤ dTwo H B j x)

end AuxPath
open AuxPath

def auxPathSpinCurveStatement : Prop :=
  auxPathWalkStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H B : Cube d L → ℝ) (j : ℕ),
    j ≤ depth d → ∀ x, spinLine H B j x = curve H 1 x (j := j) (fun _ => B)

def auxPathSpinControlStatement : Prop :=
  auxPathWalkStatement → auxPathSpinCurveStatement → auxPathDerivMeasStatement →
  ∀ (d : Dim) (L : Side), analytic d L → controls d L

def auxPathSpinMeanStatement : Prop :=
  auxPathWalkStatement → auxPathSpinCurveStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H B : Cube d L → ℝ) (j : ℕ),
    j ≤ depth d → ∀ x, dOne H B j x = walk H 1 j x (fun _ => B)

def auxPathSpinLawStatement : Prop :=
  auxPathFlatStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (j : ℕ),
    j ≤ depth d → ∀ x, (∀ B, dOne H B j x = walk H 1 j x (fun _ => B)) → firstLaw H j x

def auxPathSpinVarianceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (j : ℕ) (x : Vec d L),
    firstLaw H j x → ∀ B, 0 ≤ varianceAt H B j x

def auxPathSpinTerminalStatement : Prop :=
  auxPathSpinJetStatement →
  ∀ (d : Dim) (L : Side) (H B : Cube d L → ℝ) (x : Vec d L),
    dTwo H B 0 x = varianceAt H B 0 x

def auxPathSpinFamilyStatement : Prop :=
  auxPathWalkStatement → auxPathSpinCurveStatement → auxPathDerivMeasStatement →
  auxPathNormalizeStatement → auxPathStepStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H B : Cube d L → ℝ) (j : ℕ),
    j < depth d → ∀ x,
      let f := fun y => spinLine H B j (advance 1 x y)
      ∃ b c, family (iid (Torus d L)) (m d (j+1)) b c (fun t y => f y t)
        (fun t y => deriv (f y) t) (fun t y => deriv (deriv (f y)) t)

def auxPathRateSumStatement : Prop :=
  auxPathTiltBoundsStatement →
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (a b c : ℝ) (f g h : ℝ → A → ℝ),
    family μ a b c f g h → normalized μ a (f 0) →
    rate μ a (f 0) (g 0) (h 0) + a * tilt μ a (f 0) (g 0) ^ 2 =
      tilt μ a (f 0) (fun y => h 0 y + a * g 0 y ^ 2)

def auxPathSpinStepStatement : Prop :=
  auxPathTiltStatement → auxPathTiltBoundsStatement → auxPathRateSumStatement →
  ∀ (d : Dim) (L : Side) (H B : Cube d L → ℝ) (j : ℕ) (x : Vec d L),
    let f := fun y => spinLine H B j (advance 1 x y)
    (∃ b c, family (iid (Torus d L)) (m d (j+1)) b c (fun t y => f y t)
        (fun t y => deriv (f y) t) (fun t y => deriv (deriv (f y)) t)) →
    updateRate H B j x

def auxPathStepMonoStatement : Prop :=
  auxPathNormalizeStatement → auxPathStepStatement → auxPathTiltBoundsStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (j : ℕ),
    j < depth d → ∀ (x : Vec d L) (a : ℝ) (f g : Vec d L → ℝ),
    Measurable f → Measurable g → (∃ C, ∀ y, |f y| ≤ C ∧ |g y| ≤ C) →
    (∀ y, a * f y ≤ g y) → a * step H 1 j x f ≤ step H 1 j x g

def auxPathVarianceStepStatement : Prop :=
  auxPathNormalizeStatement → auxPathStepStatement → auxPathTiltBoundsStatement →
  auxPathStepMonoStatement →
  ∀ (d : Dim) (L : Side), analytic d L → controls d L →
    ∀ (H B : Cube d L → ℝ) (j : ℕ), j < depth d →
      (∀ x, 0 ≤ varianceAt H B j x ∧ m d j * varianceAt H B j x ≤ dTwo H B j x) →
      ∀ x, updateRate H B j x → updateRate H (sqTest B) j x →
        m d (j+1) * varianceAt H B (j+1) x ≤ dTwo H B (j+1) x

def auxPathMomentsStatement : Prop :=
  ∀ (d : Dim) (L : Side), analytic d L → scalarFacts d L

end Parisi
