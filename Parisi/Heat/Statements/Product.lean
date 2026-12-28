module
public import Parisi.Heat.Statements.Scalar

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi.Heat
open Parisi.Local

variable {I : Type}

abbrev Rest (i : I) := {j : I // j ≠ i}

open scoped Classical in
def joinAt (i : I) (y : ℝ) (r : Rest i → ℝ) : I → ℝ :=
  (Equiv.funSplitAt i ℝ).symm (y, r)

def line (q : I → ℝ) (i : I) (r : Rest i → ℝ) (y : ℝ) : I → ℝ :=
  joinAt i y (fun j => Real.sqrt (q j.val) * r j)

def slice (f : (I → ℝ) → ℝ) (q : I → ℝ) (i : I) (r : Rest i → ℝ) : ℝ → ℝ :=
  fun y => f (line q i r y)

def innerMean (f : (I → ℝ) → ℝ) (q : I → ℝ) (i : I)
    (u : ℝ) (r : Rest i → ℝ) : ℝ :=
  amp (slice f q i r) (Real.sqrt u)

def pureSecond [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ) (i : I) (x : I → ℝ) : ℝ :=
  secondDir f x (Pi.single i 1)

def averaged (f : (I → ℝ) → ℝ) (q : I → ℝ) : ℝ := heatMean q q f 0

def coeff [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ) (q : I → ℝ) (i : I) : ℝ :=
  averaged (pureSecond f i) q / 2

def regular (g : (I → ℝ) → ℝ) : Prop :=
  Continuous (averaged g) ∧
  ∀ q, Integrable (fun z => g (heatPoint q q 0 z)) (iid I).toMeasure

def boxControl (g : (I → ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ B : (I → ℝ) → ℝ, Integrable B (iid I).toMeasure ∧
    ∀ q : I → ℝ, (∀ j, |q j| ≤ R) → ∀ z, |g (heatPoint q q 0 z)| ≤ B z

def MomentsStatement : Prop :=
  ∀ (I : Type) [Fintype I] (C : ℝ), Integrable (envelope (I := I) C) (iid I).toMeasure

def BoxEstimateStatement : Prop :=
  ∀ (I : Type) [Fintype I] (C R : ℝ), 0 < C → 0 < R →
    ∃ D : ℝ, ∀ q : I → ℝ, (∀ j, |q j| ≤ R) →
      ∀ z, envelope C (heatPoint q q 0 z) ≤ envelope D z

def BoxContinuityStatement : Prop :=
  ∀ (I : Type) [Fintype I] (g : (I → ℝ) → ℝ), Continuous g → boxControl g → regular g

def ProductControlStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ),
    ContDiff ℝ 2 f → heatDomination f →
    regular f ∧ ∀ i, regular (pureSecond f i) ∧ boxControl (pureSecond f i)

def SplitStatement : Prop :=
  ∀ (I : Type) [Fintype I] (i : I) (g : (I → ℝ) → ℝ), Integrable g (iid I).toMeasure →
    (∀ᵐ r ∂(iid (Rest i)).toMeasure, Integrable (fun z => g (joinAt i z r)) standard) ∧
    Integrable (fun r => ∫ z, g (joinAt i z r) ∂standard) (iid (Rest i)).toMeasure ∧
    (∫ r, ∫ z, g (joinAt i z r) ∂standard ∂(iid (Rest i)).toMeasure) =
      ∫ z, g z ∂(iid I).toMeasure

def UpdatePointStatement : Prop :=
  ∀ (I : Type) [DecidableEq I] (q : I → ℝ) (i : I) (u z : ℝ) (r : Rest i → ℝ),
    heatPoint (Function.update q i u) (Function.update q i u) 0 (joinAt i z r) =
      line q i r (Real.sqrt u * z)

def LineStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (q : I → ℝ) (i : I) (r : Rest i → ℝ),
    ContDiff ℝ 2 (line q i r) ∧ ∀ y, HasDerivAt (line q i r) (Pi.single i 1) y

def SliceCalculusStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ), ContDiff ℝ 2 f →
    ∀ (q : I → ℝ) (i : I) (r : Rest i → ℝ),
      ContDiff ℝ 2 (line q i r) → (∀ y, HasDerivAt (line q i r) (Pi.single i 1) y) →
      ContDiff ℝ 2 (slice f q i r) ∧
      (∀ y, deriv (slice f q i r) y = fderiv ℝ f (line q i r y) (Pi.single i 1)) ∧
      deriv (deriv (slice f q i r)) = slice (pureSecond f i) q i r

def SliceBoundStatement : Prop :=
  ∀ (I : Type) [Fintype I] (q : I → ℝ) (i : I) (r : Rest i → ℝ) (C : ℝ), 0 < C →
    ∃ D : ℝ, 0 < D ∧ ∀ y, envelope C (line q i r y) ≤ Real.exp (D * (1 + |y|))

def ConditionalStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ),
    ContDiff ℝ 2 f → heatDomination f → ∀ (q : I → ℝ) (i : I) (u : ℝ), 0 ≤ u →
    ∀ r, HasDerivWithinAt (fun a => innerMean f q i a r)
      (innerMean (pureSecond f i) q i u r / 2) (Ici 0) u

def DisintegrateStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (g : (I → ℝ) → ℝ), regular g →
    ∀ (q : I → ℝ) (i : I) (u : ℝ),
      Integrable (innerMean g q i u) (iid (Rest i)).toMeasure ∧
      (∫ r, innerMean g q i u r ∂(iid (Rest i)).toMeasure) =
        averaged g (Function.update q i u)

def UpdatedBoxStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (g : (I → ℝ) → ℝ), boxControl g →
    ∀ (q : I → ℝ) (i : I), 0 ≤ q i →
    ∃ B : (I → ℝ) → ℝ, Integrable B (iid I).toMeasure ∧
      ∀ u ∈ Icc 0 (q i + 1), ∀ z, |g (heatPoint (Function.update q i u)
        (Function.update q i u) 0 z)| ≤ B z

def OuterBoundStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (g : (I → ℝ) → ℝ), boxControl g →
    ∀ (q : I → ℝ) (i : I), 0 ≤ q i →
    ∃ B : (Rest i → ℝ) → ℝ, Integrable B (iid (Rest i)).toMeasure ∧
      ∀ᵐ r ∂(iid (Rest i)).toMeasure, ∀ u ∈ Icc 0 (q i + 1), |innerMean g q i u r| ≤ B r

def SecantBoundStatement : Prop :=
  ∀ (F G : ℝ → ℝ) (a b : ℝ), 0 ≤ a →
    (∀ u, 0 ≤ u → HasDerivWithinAt F (G u / 2) (Ici 0) u) →
    (∀ u ∈ Icc 0 (a + 1), |G u| ≤ b) →
    ∀ u ∈ Icc 0 (a + 1), |F u - F a| ≤ b * |u - a|

def IntegrateSecantsStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F G : ℝ → X → ℝ) (a : ℝ), 0 ≤ a →
    (∀ u, 0 ≤ u → Integrable (F u) μ ∧ Integrable (G u) μ) →
    (∀ r, HasDerivWithinAt (fun x => F x r) (G a r / 2) (Ici 0) a) →
    (∃ B : X → ℝ, Integrable B μ ∧ ∀ᵐ r ∂μ, ∀ u ∈ Icc 0 (a + 1),
      |F u r - F a r| ≤ B r * |u - a|) →
    HasDerivWithinAt (fun x => ∫ r, F x r ∂μ) ((∫ r, G a r ∂μ) / 2) (Ici 0) a

def OuterDerivativeStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F G : ℝ → X → ℝ) (a : ℝ), 0 ≤ a →
    (∀ u, 0 ≤ u → Integrable (F u) μ ∧ Integrable (G u) μ) →
    (∀ u, 0 ≤ u → ∀ r, HasDerivWithinAt (fun x => F x r) (G u r / 2) (Ici 0) u) →
    (∃ B : X → ℝ, Integrable B μ ∧ ∀ᵐ r ∂μ, ∀ u ∈ Icc 0 (a + 1), |G u r| ≤ B r) →
    HasDerivWithinAt (fun x => ∫ r, F x r ∂μ) ((∫ r, G a r ∂μ) / 2) (Ici 0) a

def CoordinateStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ),
    ContDiff ℝ 2 f → heatDomination f → ∀ (q : I → ℝ), (∀ j, 0 ≤ q j) →
    ∀ i, HasDerivWithinAt (fun x => averaged f (Function.update q i x))
      (coeff f q i) (Ici 0) (q i)

end Parisi.Heat
