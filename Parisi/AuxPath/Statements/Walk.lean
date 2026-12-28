module
public import Parisi.AuxPath.Statements.Tilt

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Parisi
open Spatial

namespace AuxPath
abbrev Cube (d : Dim) (L : Side) := Spin (Torus d L)
abbrev Hist (d : Dim) (L : Side) (j : ℕ) := Fin j → Vec d L
abbrev Pay (d : Dim) (L : Side) (j : ℕ) := Hist d L j → Cube d L → ℝ

def analytic (d : Dim) (L : Side) : Prop :=
  (∀ (s : ℝ) (j : ℕ), j ≤ depth d →
    ContDiff ℝ ∞ (fun w : (Cube d L → ℝ) × Vec d L => backward w.1 s j w.2)) ∧
  (∀ (s : ℝ) (j : ℕ), j < depth d → ∀ (H : Cube d L → ℝ) (x : Vec d L),
    Integrable (fun y => Real.exp ((((levels d : ℝ) - (j+1 : ℕ)) / levels d) *
      backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a))) (iid (Torus d L)).toMeasure)

def m (d : Dim) (j : ℕ) : ℝ := ((levels d : ℝ) - j) / levels d

variable {d : Dim} {L : Side} {j : ℕ}

def posAt (s : ℝ) (x : Vec d L) (w : Hist d L j) (k : ℕ) : Vec d L :=
  fun a => x a + s * Real.sqrt (delta d) * ∑ i, if i.val < k then w i a else 0

def advance (s : ℝ) (x y : Vec d L) : Vec d L :=
  fun a => x a + s * Real.sqrt (delta d) * y a

def nextLog (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (x y : Vec d L) : ℝ :=
  backward H s j (advance s x y)

def step (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (x : Vec d L) (g : Vec d L → ℝ) : ℝ :=
  tilt (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) g

def endEnergy (H : Cube d L → ℝ) (x : Vec d L) (σ : Cube d L) : ℝ :=
  H σ + twist (fun _ => 1) x σ

def spinAvg (E B : Cube d L → ℝ) : ℝ :=
  (∑ σ, Real.exp (E σ) * B σ) / partition E

def tailPay (F : Pay d L (j+1)) (y : Vec d L) : Pay d L j :=
  fun w => F (Fin.cons y w)

def walk (H : Cube d L → ℝ) (s : ℝ) :
    (j : ℕ) → Vec d L → Pay d L j → ℝ
  | 0, x, F => spinAvg (endEnergy H x) (F Fin.elim0)
  | j+1, x, F => step H s j x (fun y => walk H s j (advance s x y) (tailPay F y))

def allowed (F : Pay d L j) (b : ℝ) : Prop :=
  0 ≤ b ∧ Measurable (Function.uncurry F) ∧ ∀ w σ, |F w σ| ≤ b

def payout (H : Cube d L → ℝ) (s : ℝ) (x : Vec d L) (F : Pay d L j)
    (t : ℝ) (w : Hist d L j) : ℝ :=
  Real.log (partition (fun σ => endEnergy H (posAt s x w j) σ + t * F w σ))

def curve (H : Cube d L → ℝ) (s : ℝ) (x : Vec d L) (F : Pay d L j) (t : ℝ) : ℝ :=
  Cascade.markRec j (fun i => m d (j - i.val)) (fun _ => iid (Torus d L))
    (payout H s x F t)

def goodCurve (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) : Prop :=
  ∀ (x : Vec d L) (F : Pay d L j) (b : ℝ), allowed F b →
    let f := curve H s x F
    f 0 = backward H s j x ∧
    jet f (deriv f) (deriv (deriv f)) b (2 * (j+1 : ℝ) * b^2) ∧
    deriv f 0 = walk H s j x F

end AuxPath
open AuxPath

def auxPathStepStatement : Prop :=
  auxPathNormalizeStatement → ∀ (d : Dim) (L : Side), analytic d L →
    ∀ (H : Cube d L → ℝ) (s : ℝ) (j : ℕ), j < depth d → ∀ x : Vec d L,
      0 < m d (j+1) ∧ m d (j+1) ≤ 1 ∧
      regular (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) ∧
      normalized (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) ∧
      backward H s (j+1) x = logMean (iid (Torus d L)) (m d (j+1)) (nextLog H s j x)

def auxPathPositionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (s : ℝ) (x y : Vec d L) (j : ℕ) (w : Hist d L j) (k : ℕ),
    posAt s x (Fin.cons y w : Hist d L (j+1)) (k+1) =
      posAt s (advance s x y) w k

def auxPathTailStatement : Prop :=
  auxPathPositionStatement →
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ) (x : Vec d L) (j : ℕ)
    (F : Pay d L (j+1)) (b : ℝ), allowed F b →
    (∀ y, allowed (tailPay F y) b) ∧
    ∀ t, curve H s x F t = logMean (iid (Torus d L)) (m d (j+1))
      (fun y => curve H s (advance s x y) (tailPay F y) t)

def auxPathCurveMeasStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ) (x : Vec d L) (j : ℕ)
    (F : Pay d L (j+1)) (b : ℝ), allowed F b → ∀ t,
      Measurable (fun y => curve H s (advance s x y) (tailPay F y) t)

def auxPathDerivMeasStatement : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (f : A → ℝ → ℝ),
    (∀ t, Measurable (fun y => f y t)) →
    (∀ y t, HasDerivAt (f y) (deriv (f y) t) t) →
    ∀ t, Measurable (fun y => deriv (f y) t)

def auxPathSpinJetStatement : Prop :=
  ∀ (d : Dim) (L : Side) (E B : Cube d L → ℝ) (b : ℝ), 0 ≤ b → (∀ σ, |B σ| ≤ b) →
    let f := fun t : ℝ => Real.log (partition (fun σ => E σ + t * B σ))
    let g := fun t : ℝ => spinAvg (fun σ => E σ + t * B σ) B
    let h := fun t : ℝ => spinAvg (fun σ => E σ + t * B σ) (fun σ => B σ ^ 2) - g t ^ 2
    jet f g h b (2 * b^2)

def auxPathCurveZeroStatement : Prop :=
  auxPathSpinJetStatement →
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ), goodCurve H s 0

def auxPathCurveFamilyStatement : Prop :=
  auxPathCurveMeasStatement → auxPathDerivMeasStatement →
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ) (j : ℕ), goodCurve H s j →
    ∀ (x : Vec d L) (F : Pay d L (j+1)) (b : ℝ), allowed F b →
      (∀ y, allowed (tailPay F y) b) → 0 < m d (j+1) → m d (j+1) ≤ 1 →
      regular (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) →
      let f := fun y => curve H s (advance s x y) (tailPay F y)
      family (iid (Torus d L)) (m d (j+1)) b (2 * (j+1 : ℝ) * b^2)
        (fun t y => f y t) (fun t y => deriv (f y) t) (fun t y => deriv (deriv (f y)) t)

def auxPathCurveStepStatement : Prop :=
  auxPathNormalizeStatement → auxPathStepStatement → auxPathPositionStatement →
  auxPathTailStatement → auxPathCurveMeasStatement → auxPathDerivMeasStatement →
  auxPathCurveFamilyStatement → auxPathTiltStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (s : ℝ) (j : ℕ),
    j < depth d → goodCurve H s j → goodCurve H s (j+1)

def auxPathWalkStatement : Prop :=
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (s : ℝ) (j : ℕ),
    j ≤ depth d → goodCurve H s j

end Parisi
