module
public import Parisi.AuxLevel.Statements.Targets

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Parisi
open Spatial
variable {d : Dim} {L : Side}

abbrev ALTable (d : Dim) (L : Side) := ALSpin d L → ℝ

def alLip (n : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (H G : ALTable d L) (x y : Vec d L),
    |backward H 1 n x - backward G 1 n y| ≤ ‖H-G‖ + alN d L * ‖x-y‖

def alTiltParam (d : Dim) (n : ℕ) : ℝ :=
  ((levels d : ℝ) - (n+1 : ℕ)) / levels d

def alStep (x y : Vec d L) : Vec d L := fun i => x i + Real.sqrt (delta d) * y i

def alW (a : ℝ) (f : Vec d L → ℝ) (x y : Vec d L) : ℝ :=
  Real.exp (a * f (alStep x y))

def alZ (a : ℝ) (f : Vec d L → ℝ) (x : Vec d L) : ℝ :=
  ∫ y, alW a f x y ∂(iid (Torus d L)).toMeasure

def alDom (a : ℝ) (f : Vec d L → ℝ) : Prop :=
  ∀ x, ∃ B : Vec d L → ℝ, Integrable B (iid (Torus d L)).toMeasure ∧
    ∀ u, ‖u-x‖ ≤ 1 → ∀ y, alW a f u y ≤ B y

def alFinite (a : ℝ) (f : Vec d L → ℝ) : Prop :=
  ∀ x, Integrable (alW a f x) (iid (Torus d L)).toMeasure ∧ 0 < alZ a f x

def ALStartLipStatement : Prop := ∀ d L, alLip 0 d L

def ALTiltParamStatement : Prop :=
  ∀ d n, n < depth d → 0 < alTiltParam d n ∧ alTiltParam d n ≤ 1

def ALTiltDomStatement : Prop :=
  ALMomentsStatement → ∀ (d : Dim) (L : Side) n, alLip n d L →
    ∀ (a : ℝ) (H : ALTable d L), 0 < a → alDom a (backward H 1 n)

def ALJointStatement : Prop :=
  ∀ (d : Dim) (L : Side) n, alLip n d L →
    Continuous (fun q : ALTable d L × Vec d L => backward q.1 1 n q.2)

def ALTiltFiniteStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : ℝ) (f : Vec d L → ℝ), Continuous f → alDom a f → alFinite a f

def ALTiltLipStatement : Prop :=
  ∀ (d : Dim) (L : Side) n, alLip n d L → 0 < alTiltParam d n →
    (∀ H : ALTable d L, alFinite (alTiltParam d n) (backward H 1 n)) → alLip (n+1) d L

def ALLipStatement : Prop :=
  ALMomentsStatement → ∀ (d : Dim) (L : Side) n, n ≤ depth d → alLip n d L

def alD (f : Vec d L → ℝ) (i : Torus d L) (x : Vec d L) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def alDD (f : Vec d L → ℝ) (i j : Torus d L) (x : Vec d L) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1)

def alBounds (n : ℕ) (f : Vec d L → ℝ) : Prop :=
  (∀ i x, |alD f i x| ≤ 1) ∧ (∀ i j x, |alDD f i j x| ≤ 2 * ((n : ℝ)+1))

def alT (a : ℝ) (f : Vec d L → ℝ) (i : Torus d L) (x : Vec d L) : ℝ :=
  ∫ y, alW a f x y * alD f i (alStep x y) ∂(iid (Torus d L)).toMeasure

def alU (a : ℝ) (f : Vec d L → ℝ) (i j : Torus d L) (x : Vec d L) : ℝ :=
  ∫ y, alW a f x y * (alDD f i j (alStep x y) +
    a * alD f i (alStep x y) * alD f j (alStep x y)) ∂(iid (Torus d L)).toMeasure

def alLine (x : Vec d L) (i : Torus d L) (t : ℝ) : Vec d L := x + t • Pi.single i 1

def alZD (a : ℝ) (f : Vec d L → ℝ) : Prop :=
  ∀ i x, HasDerivAt (fun t => alZ a f (alLine x i t)) (a * alT a f i x) 0

def alTD (a : ℝ) (f : Vec d L → ℝ) : Prop :=
  ∀ i j x, HasDerivAt (fun t => alT a f i (alLine x j t)) (alU a f i j x) 0

def alNext (a : ℝ) (f : Vec d L → ℝ) (x : Vec d L) : ℝ := Real.log (alZ a f x) / a

def alTerminalWeight (H : ALTable d L) (x : Vec d L) (σ : ALSpin d L) : ℝ :=
  Real.exp (H σ + twist (fun _ => 1) x σ)

def alTerminalMean (H : ALTable d L) (x : Vec d L) (i : Torus d L) : ℝ :=
  (∑ σ, alTerminalWeight H x σ * sign (σ i)) / ∑ σ, alTerminalWeight H x σ

def ALBaseFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : ALTable d L), ContDiff ℝ ∞ (backward H 1 0) →
    ∀ i x, alD (backward H 1 0) i x = alTerminalMean H x i ∧ |alTerminalMean H x i| ≤ 1

def ALBaseSecondStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : ALTable d L), ContDiff ℝ ∞ (backward H 1 0) →
    (∀ i x, alD (backward H 1 0) i x = alTerminalMean H x i ∧ |alTerminalMean H x i| ≤ 1) →
    ∀ i j x, |alDD (backward H 1 0) i j x| ≤ 2

def ALBaseBoundsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : ALTable d L), ContDiff ℝ ∞ (backward H 1 0) →
    alBounds 0 (backward H 1 0)

def ALDenDiffStatement : Prop :=
  ∀ (d : Dim) (L : Side) n (a : ℝ) (f : Vec d L → ℝ), 0 < a → a ≤ 1 →
    ContDiff ℝ ∞ f → alBounds n f → alDom a f → alFinite a f → alZD a f

def ALNumDiffStatement : Prop :=
  ∀ (d : Dim) (L : Side) n (a : ℝ) (f : Vec d L → ℝ), 0 < a → a ≤ 1 →
    ContDiff ℝ ∞ f → alBounds n f → alDom a f → alFinite a f → alTD a f

def ALTiltRatiosStatement : Prop :=
  ∀ (d : Dim) (L : Side) n (a : ℝ) (f : Vec d L → ℝ), 0 < a → a ≤ 1 →
    ContDiff ℝ ∞ f → alBounds n f → alFinite a f →
    (∀ i x, |alT a f i x| ≤ alZ a f x) ∧
    (∀ i j x, |alU a f i j x| ≤ (2 * ((n : ℝ)+1) + 1) * alZ a f x)

def ALLogGradientStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : ℝ) (f : Vec d L → ℝ), 0 < a →
    ContDiff ℝ ∞ (alNext a f) → alFinite a f → alZD a f →
    ∀ i x, alD (alNext a f) i x = alT a f i x / alZ a f x

def ALLogHessianStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : ℝ) (f : Vec d L → ℝ),
    ContDiff ℝ ∞ (alNext a f) → alFinite a f → alZD a f → alTD a f →
    (∀ i x, alD (alNext a f) i x = alT a f i x / alZ a f x) →
    ∀ i j x, alDD (alNext a f) i j x = alU a f i j x / alZ a f x -
      a * alD (alNext a f) i x * alD (alNext a f) j x

def ALRatioBoundStatement : Prop :=
  ∀ (n : ℕ) (a Z T S U : ℝ), 0 < a → a ≤ 1 → 0 < Z → |T| ≤ Z → |S| ≤ Z →
    |U| ≤ (2 * ((n : ℝ)+1) + 1) * Z →
    |T/Z| ≤ 1 ∧ |U/Z - a * (T/Z) * (S/Z)| ≤ 2 * (((n+1 : ℕ) : ℝ)+1)

def ALNextBoundsStatement : Prop :=
  ∀ (d : Dim) (L : Side) n (a : ℝ) (f : Vec d L → ℝ), 0 < a → a ≤ 1 →
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ (alNext a f) → alBounds n f →
    alDom a f → alFinite a f → alBounds (n+1) (alNext a f)

def ALBackwardBoundsStatement : Prop :=
  ALMomentsStatement → ∀ (d : Dim) (L : Side) (H : ALTable d L),
    (∀ n ≤ depth d, ContDiff ℝ ∞ (backward H 1 n)) →
    ∀ n ≤ depth d, alBounds n (backward H 1 n)

def alRegular (p : Parameters) (d : Dim) (L : Side) : Prop :=
  (∀ σ : ALSpin d L, ∃ C : ℝ, 0 < C ∧ ∀ z : ALInput d L,
     |pathLog p 1 z σ| ≤ C * (1 + ‖z‖)) ∧
  (∀ k ≤ depth d, ∀ i, Measurable (fun z : ALInput d L => levelGradient p z k i)) ∧
  (∀ k ≤ depth d, ∀ i j, Measurable (fun z : ALInput d L => levelHessian p z k i j)) ∧
  (∀ k ≤ depth d, ∀ i j, Measurable (fun z : ALInput d L => levelCov p z k i j)) ∧
  (∀ k ≤ depth d, ∀ (z : ALInput d L) i j,
    |levelHessian p z k i j| ≤ 2 * (levels d : ℝ))

def alInputBounds (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ALInput d L,
    ‖profileEnergy p (torusK d L) (noisePart z)‖ ≤ C * ‖z‖ ∧
    (∀ k, ‖pathAt (pathPart z) k‖ ≤ C * ‖z‖) ∧
    ∀ σ, |twist (fun _ => 1) (pathAt (pathPart z) (depth d)) σ| ≤ C * ‖z‖

def ALInputBoundsStatement : Prop := ∀ p d L, alInputBounds p d L

def ALPathGrowthStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alInputBounds p d L → (∀ n ≤ depth d, alLip n d L) →
    ∀ σ : ALSpin d L, ∃ C : ℝ, 0 < C ∧ ∀ z : ALInput d L,
      |pathLog p 1 z σ| ≤ C * (1 + ‖z‖)

def alContinuous (d : Dim) (L : Side) : Prop :=
  ∀ n ≤ depth d, Continuous (fun q : ALTable d L × Vec d L => backward q.1 1 n q.2)

def ALGradMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alContinuous d L → ∀ k ≤ depth d, ∀ i,
    Measurable (fun q : ALInput d L × Vec d L => alD (levelFun p q.1 1 k) i q.2)

def ALHessMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L →
    (∀ k ≤ depth d, ∀ i,
      Measurable (fun q : ALInput d L × Vec d L => alD (levelFun p q.1 1 k) i q.2)) →
    ∀ k ≤ depth d, ∀ i j, Measurable (fun z : ALInput d L => levelHessian p z k i j)

def ALPairMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alContinuous d L →
    ∀ k ≤ depth d, ∀ i j, Measurable (fun z : ALInput d L => levelSpinPair p z k i j)

def ALHessBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L →
    (∀ H : ALTable d L, (∀ n ≤ depth d, ContDiff ℝ ∞ (backward H 1 n)) →
      ∀ n ≤ depth d, alBounds n (backward H 1 n)) →
    ∀ k ≤ depth d, ∀ (z : ALInput d L) i j,
      |levelHessian p z k i j| ≤ 2 * (levels d : ℝ)

def ALRegularStatement : Prop :=
  ALMomentsStatement → ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L →
    alRegular p d L

end Parisi
