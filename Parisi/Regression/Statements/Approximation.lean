module
public import Parisi.Regression.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {C : Radius}

def regA (p : Parameters) (C : Radius) (ω : ℝ) :=
  |regH ω| * regT p C + 2 * regTailBound p C

def regP (p : Parameters) (C : Radius) (ω : ℝ) :=
  3 * ((ω^2 + 4) * regD p + ((|regH ω| + 2 * |ω|) * regD p * C.val)^2)

def regS (p : Parameters) (C : Radius) (ω : ℝ) :=
  2 * (Real.exp (4 * regT p C) * regTailBound p C + Real.exp (2 * regA p C ω))

def regRate (p : Parameters) (C : Radius) (ω : ℝ) :=
  Real.sqrt (regP p C ω) * Real.sqrt (regS p C ω)

def regConstExp (p : Parameters) (s : RegSite C) (ω : ℝ) : ℂ :=
  ↑(ω * regCenter p s) * Complex.I - ↑(2 * regCenter p s) +
    ↑(regH ω * (p.t * regRow s))

def regFactor (p : Parameters) (s : RegSite C) (ω : ℝ) :=
  Complex.exp (regConstExp p s ω)

def regTarget (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ) (x : RegObs s.U) : ℂ :=
  regConstExp p s ω + ↑(-2 * ω * p.t * regR s x.2 0 a) * Complex.I

def regDiff (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ) (x : RegObs s.U) :=
  ‖regZ p s ω a x - regTarget p s ω a x‖

def regSize (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ) (x : RegObs s.U) :=
  Real.exp (regZ p s ω a x).re + Real.exp (regTarget p s ω a x).re

def regPrefactor (p : Parameters) (s : RegSite C) (ω : ℝ) : Prop :=
  Real.exp (-regA p C ω) ≤ ‖regFactor p s ω‖ ∧
    ∀ a x, (regTarget p s ω a x).re ≤ regA p C ω ∧
      Complex.exp (regTarget p s ω a x) =
        regFactor p s ω * fourier p ω (regR s x.2 0 a)

def regPoint (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ) (x : RegObs s.U) :=
  Complex.exp (regZ p s ω a x) - regFactor p s ω * fourier p ω (regR s x.2 0 a)

def regL2 {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (B : ℝ) : Prop :=
  Measurable f ∧ Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ B

def regApproximation (p : Parameters) (s : RegSite C) (ω : ℝ) : Prop :=
  Real.exp (-regA p C ω) ≤ ‖regFactor p s ω‖ ∧
  ∀ a, Integrable (regPoint p s ω a) (regLaw p s) ∧
    (∫ x, ‖regPoint p s ω a x‖ ∂regLaw p s) ≤ regRate p C ω * Real.sqrt (regB s)

def RegFactorBoundsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ), regRowFacts p s →
    |regCenter p s| ≤ regTailBound p C → regPrefactor p s ω

def RegExpSegmentStatement : Prop :=
  ∀ z w : ℂ, ‖Complex.exp z - Complex.exp w‖ ≤
    ‖z - w‖ * (Real.exp z.re + Real.exp w.re)

def RegExponentMapsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ),
    Measurable (regDiff p s ω a) ∧ Measurable (regSize p s ω a) ∧
      Measurable (regPoint p s ω a)

def RegDifferenceStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ), regCovFacts p s →
    ∀ x, regDiff p s ω a x ≤ |ω| * |regM p s 0 x - regCenter p s| +
      2 * |regM p s a x - regCenter p s| + (|regH ω| + 2 * |ω|) * regD p * regB s

def RegSquareArithmeticStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (ω b : ℝ), 0 ≤ b → b ≤ C.val^2 →
    ∀ (d x y : ℝ), 0 ≤ d → d ≤ |ω| * |x| + 2 * |y| + (|regH ω| + 2 * |ω|) * regD p * b →
      d^2 ≤ 3 * (ω^2 * x^2 + 4 * y^2 + ((|regH ω| + 2 * |ω|) * regD p * C.val)^2 * b)

def RegSquareIntegralStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ),
    IsProbabilityMeasure (regLaw p s) → regFluctuation p s → Measurable (regDiff p s ω a) →
    (∀ x, regDiff p s ω a x ^ 2 ≤ 3 * (ω^2 * (regM p s 0 x - regCenter p s)^2 +
      4 * (regM p s a x - regCenter p s)^2 + ((|regH ω| + 2 * |ω|) * regD p * C.val)^2 * regB s)) →
    regL2 (regLaw p s) (regDiff p s ω a) (regP p C ω * regB s)

def RegSizeArithmeticStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ), regRowFacts p s →
    regCovFacts p s → regPrefactor p s ω →
    ∀ x, regSize p s ω a x ^ 2 ≤ 2 * (Real.exp (4 * regT p C) * regTails (regM p s a x)
      + Real.exp (2 * regA p C ω))

def RegSizeIntegralStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ),
    IsProbabilityMeasure (regLaw p s) → regMoments p s → Measurable (regSize p s ω a) →
    (∀ x, regSize p s ω a x ^ 2 ≤ 2 * (Real.exp (4 * regT p C) * regTails (regM p s a x)
      + Real.exp (2 * regA p C ω))) →
    regL2 (regLaw p s) (regSize p s ω a) (regS p C ω)

def RegCauchyStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (u v : X → ℝ) (f : X → ℂ)
    (B D : ℝ), regL2 μ u B → regL2 μ v D → Measurable f →
    (∀ x, ‖f x‖ ≤ u x * v x) →
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt B * Real.sqrt D

def RegPrefactorStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), regMoments p s →
    ∀ ω, regPrefactor p s ω

def RegZeroFrequencyStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regFactor p s 0 = ↑(Real.exp (2 * (p.t * regRow s) - 2 * regCenter p s)) ∧
    0 < (regFactor p s 0).re

def RegDiffL2Statement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), IsProbabilityMeasure (regLaw p s) →
    regFluctuation p s → ∀ ω a, regL2 (regLaw p s) (regDiff p s ω a) (regP p C ω * regB s)

def RegSizeL2Statement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), IsProbabilityMeasure (regLaw p s) →
    regMoments p s → ∀ ω a, regL2 (regLaw p s) (regSize p s ω a) (regS p C ω)

def RegApproximationStatement : Prop :=
  GaussianStatement → ReplicasStatement → ShiftedFieldsStatement → GaugeStatement →
    BrascampStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ),
    regApproximation p s ω

end Parisi
