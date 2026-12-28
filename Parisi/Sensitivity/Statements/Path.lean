module
public import Parisi.Sensitivity.Statements.Basic
public import Parisi.Sensitivity.Statements.Targets

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi
open Local Contracts

section
variable {V : Type} [Fintype V] [DecidableEq V]

def sensCov (a : Noise V) (f g : Noise V → ℝ) (z : Noise V) : ℝ :=
  sensAvg a (fun y => f y * g y) z - sensAvg a f z * sensAvg a g z

def sensECov (a : Noise V) (f g : Noise V → ℝ) : ℝ :=
  ∫ z, sensCov a f g z ∂sensNoise V

end

def sensLine {V : Type} (a d : Noise V) (s : ℝ) : Noise V :=
  fun j => a j + s * d j

def SensLinearTestStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Noise V),
    SensTest (Real.sqrt (sqNorm w)) (lin w)

def SensFieldTestStatement : Prop :=
  SensOddBoundStatement →
    ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (ψ : ℝ → ℝ), SensOdd ψ →
      SensTest (V := V) (2 * Real.sqrt (p.γ * Fintype.card V)) (sensFieldFun p ψ)

def SensGaugeSizeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : ℝ) (f : Noise V → ℝ), SensTest L f →
    ∀ σ z, |f (gaugeNoise σ z)| ≤ L * Real.sqrt (sqNorm z)

def SensGaugeSizeStepStatement : Prop :=
  SensSignsStatement → SensGaugeSizeStatement

def SensAvgRegularStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (L : ℝ) (f : Noise V → ℝ),
    SensTest L f →
    Continuous (sensAvg a f) ∧ Integrable (sensAvg a f) (sensNoise V) ∧
    Integrable (fun z => sensAvg a f z ^ 2) (sensNoise V) ∧
    ∀ z, |sensAvg a f z| ≤ L * Real.sqrt (sqNorm z)

def SensAvgRegularStepStatement : Prop :=
  SensWeightsStatement → SensGaugeSizeStatement → SensMomentsStatement → SensAvgRegularStatement

def SensCovRegularStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (L M : ℝ) (f g : Noise V → ℝ),
    SensTest L f → SensTest M g →
    Continuous (sensCov a f g) ∧ Integrable (sensCov a f g) (sensNoise V) ∧
    ∀ z, |sensCov a f g z| ≤ 2 * L * M * sqNorm z

def SensCovRegularStepStatement : Prop :=
  SensWeightsStatement → SensGaugeSizeStatement → SensMomentsStatement →
    SensAvgRegularStatement → SensCovRegularStatement

def SensGaugeBoundedStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (f : Noise V → ℝ)
      (B : ℝ), 0 < B → Measurable f → (∀ z, |f z| ≤ B) →
    sensObs a f = ∫ z, f z ∂marginalGauge a

def SensGaugeBoundedStepStatement : Prop :=
  GaugeStatement → SensGaugeBoundedStatement

def SensTruncateStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (f H : Noise V → ℝ),
    Continuous f → Integrable H (sensNoise V) → (∀ σ z, |f (gaugeNoise σ z)| ≤ H z) →
    Integrable f (marginalGauge a) →
    sensObs a f = ∫ z, f z ∂marginalGauge a

def SensTruncateStepStatement : Prop :=
  SensGaugeBoundedStatement → SensWeightsStatement → SensTruncateStatement

def SensGaugeMomentsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (P : Law (Noise V)),
    P.toMeasure = marginalGauge a → ∀ (L : ℝ) (f : Noise V → ℝ), SensTest L f →
    Integrable (fun z => f z ^ 2) P.toMeasure →
    sensObs a f = ∫ z, f z ∂P.toMeasure ∧
    sensObs a (fun z => f z ^ 2) = ∫ z, f z ^ 2 ∂P.toMeasure

def SensGaugeMomentsStepStatement : Prop :=
  SensTruncateStatement → SensGaugeSizeStatement → SensMomentsStatement →
    SensGaugeMomentsStatement

def SensTotalVarianceStatement : Prop :=
  SensAvgRegularStatement → SensCovRegularStatement → SensGaugeMomentsStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (P : Law (Noise V)),
    P.toMeasure = marginalGauge a → ∀ (L : ℝ) (f : Noise V → ℝ), SensTest L f →
    Integrable (fun z => f z ^ 2) P.toMeasure →
    sensECov a f f ≤ varOf P f

def SensVarianceStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (L : ℝ) (f : Noise V → ℝ),
    SensTest L f → sensECov a f f ≤ L ^ 2

def SensCovPositiveStatement : Prop :=
  SensWeightsStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a z : Noise V) (f g : Noise V → ℝ) (x : ℝ),
    0 ≤ sensCov a f f z * (x * x) + (2 * sensCov a f g z) * x + sensCov a g g z

def SensCSStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (L M : ℝ) (f g : Noise V → ℝ),
    SensTest L f → SensTest M g → |sensECov a f g| ≤ L * M

def SensCSStepStatement : Prop :=
  SensWeightsStatement → SensCovPositiveStatement → SensCovRegularStatement →
    SensVarianceStatement → SensCSStatement

def SensFixedPointDiffStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a d z : Noise V) (f : Noise V → ℝ) (s : ℝ),
    HasDerivAt (fun r => sensAvg (sensLine a d r) f z)
      (sensCov (sensLine a d s) f (lin d) z) s

def SensFixedPointDiffStepStatement : Prop :=
  SensQuotientStatement → SensFixedPointDiffStatement

def SensFixedDiffStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a d : Noise V) (L : ℝ) (f : Noise V → ℝ),
    SensTest L f → ∀ s : ℝ, HasDerivAt (fun r => sensObs (sensLine a d r) f)
      (sensECov (sensLine a d s) f (lin d)) s

def SensFixedDiffStepStatement : Prop :=
  SensFixedPointDiffStatement → SensMomentsStatement → SensLinearTestStatement →
    SensAvgRegularStatement → SensCovRegularStatement → SensFixedDiffStatement

def SensSegmentStatement : Prop :=
  ∀ (F R : ℝ → ℝ) (B : ℝ), (∀ s : ℝ, HasDerivAt F (R s) s) →
    (∀ s ∈ Icc (0 : ℝ) 1, |R s| ≤ B) → |F 1 - F 0| ≤ B

def SensFixedBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a d : Noise V) (L : ℝ) (f : Noise V → ℝ),
    SensTest L f →
      |sensObs (sensLine a d 1) f - sensObs (sensLine a d 0) f| ≤ L * Real.sqrt (sqNorm d)

def sensDelta {V : Type} (p : Parameters) (K K' : Profile V) : Noise V :=
  amplitudes p K' - amplitudes p K

def SensDeltaStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K K' : Profile V),
    sensLine (amplitudes p K) (sensDelta p K K') 0 = amplitudes p K ∧
    sensLine (amplitudes p K) (sensDelta p K K') 1 = amplitudes p K' ∧
    sqNorm (sensDelta p K K') = amplitudeCost p K K' ∧ 0 ≤ amplitudeCost p K K'

def SensFieldScaleStatement : Prop :=
  ∀ (N γ D X Y : ℝ), 0 < N → 0 < γ → 0 ≤ D →
    |Y - X| ≤ 2 * Real.sqrt (γ * N) * Real.sqrt D →
    |Y / N - X / N| ≤ 2 * Real.sqrt (γ * D / N)

end Parisi
