module
public import Parisi.SingleTransfer.Statements.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Parisi.ST Local Contracts

namespace ST.Sm
variable {I : Type} [Fintype I]

def Growth (g : (I → ℝ) → ℝ) : Prop :=
  Measurable g ∧ ∃ A : ℝ, 0 < A ∧ ∀ y, |g y| ≤ Local.envelope A y

def dual (y : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, y i • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)

def DualFacts (I : Type) [Fintype I] : Prop :=
  Continuous (dual (I := I)) ∧
  (∀ y x : I → ℝ, dual y x = lin x y) ∧
  (∀ y : I → ℝ, ‖dual y‖ ≤ ∑ i, |y i|) ∧
  ∀ x y : I → ℝ, |lin x y| ≤ ‖x‖ * ∑ i, |y i|

def insert (v : I → ℝ) (g : (I → ℝ) → ℝ) (y : I → ℝ) : ℝ := lin v y * g y

def kernel (g : (I → ℝ) → ℝ) (x y : I → ℝ) : ℝ := Real.exp (lin x y) * g y

def diffKernel (g : (I → ℝ) → ℝ) (x y : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  kernel g x y • dual y

def laplace (g : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∫ y, kernel g x y ∂(iid I).toMeasure

def KernelFacts (g : (I → ℝ) → ℝ) : Prop :=
  (∀ x, Measurable (kernel g x)) ∧ (∀ x, Measurable (diffKernel g x)) ∧
  ∀ y x, HasFDerivAt (fun u => kernel g u y) (diffKernel g x y) x

def Dominated (g : (I → ℝ) → ℝ) : Prop :=
  ∀ x : I → ℝ, ∃ h : (I → ℝ) → ℝ, Integrable h (iid I).toMeasure ∧
    (∀ y, |kernel g x y| ≤ h y) ∧
    ∀ y u, u ∈ Metric.ball x 1 → ‖diffKernel g u y‖ ≤ h y

def LaplaceFacts (g : (I → ℝ) → ℝ) : Prop :=
  (∀ x, Integrable (kernel g x) (iid I).toMeasure) ∧ Differentiable ℝ (laplace g) ∧
  ∀ x v, Integrable (kernel (insert v g) x) (iid I).toMeasure ∧
    fderiv ℝ (laplace g) x v = laplace (insert v g) x

def density (a y : I → ℝ) : ℝ := Real.exp (lin a y - sqNorm a / 2)

def Exponents (a v : I → ℝ) : Prop :=
    (∀ y : I → ℝ, (density a y : ℂ) * Complex.exp ((lin v y : ℂ) * Complex.I) =
      Complex.exp (-(sqNorm a : ℂ) / 2) *
        Complex.exp (∑ i, ((a i : ℂ) + (v i : ℂ) * Complex.I) * (y i : ℂ))) ∧
    Complex.exp (-(sqNorm a : ℂ) / 2) *
        Complex.exp ((∑ i, ((a i : ℂ) + (v i : ℂ) * Complex.I) ^ 2) / 2) =
      Complex.exp ((lin v a : ℂ) * Complex.I) *
        Complex.exp ((∑ i, ((0 : ℂ) + (v i : ℂ) * Complex.I) ^ 2) / 2)

def CharIdentity (a : I → ℝ) : Prop :=
  Integrable (density a) (iid I).toMeasure ∧
  ∀ v : I → ℝ,
    (∫ y, (density a y : ℂ) * Complex.exp ((lin v y : ℂ) * Complex.I) ∂(iid I).toMeasure) =
      ∫ y, Complex.exp ((lin v (a + y) : ℂ) * Complex.I) ∂(iid I).toMeasure

def ShiftLaw (a : I → ℝ) : Prop :=
  ((iid I).toMeasure.map (a + ·)) =
    (iid I).toMeasure.withDensity (fun y => ENNReal.ofReal (density a y))

def tilted (q : ℝ) (g : (I → ℝ) → ℝ) (h : I → ℝ) : ℝ :=
  Real.exp (-(sqNorm (q • h)) / 2) * laplace g (q • h)

def ratio (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

variable {d : Dim} {L : Side}

def slice (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L) (w : W d L) (σ : X d L)
    (y : W d L) : ℝ := f (rot Z θ w y) σ

def majorant (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L) (w : W d L) : ℝ :=
  ratio θ ^ 2 * ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L

def Score (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L) : Prop :=
  (∀ σ, ContDiff ℝ ∞ fun w => stSmooth Z θ f w σ) ∧
  ∀ w σ v, Integrable (fun y => lin v y * slice Z θ f w σ y) (μ d L) ∧
    fderiv ℝ (fun u => stSmooth Z θ f u σ) w v =
    ratio θ * ∫ y, lin v y * slice Z θ f w σ y ∂μ d L

end ST.Sm
open Parisi.ST.Sm

def StSmDualStatement : Prop := ∀ (I : Type) [Fintype I], DualFacts I

def StSmInsertStatement : Prop :=
  ∀ {I : Type} [Fintype I], DualFacts I →
    ∀ g : (I → ℝ) → ℝ, Growth g → ∀ v, Growth (Sm.insert v g)

def StSmKernelStatement : Prop :=
  ∀ {I : Type} [Fintype I], DualFacts I →
    ∀ g : (I → ℝ) → ℝ, Growth g → KernelFacts g

def StSmDomStatement : Prop :=
  GaussianStatement → ∀ {I : Type} [Fintype I], DualFacts I →
    ∀ g : (I → ℝ) → ℝ, Growth g → Dominated g

def StSmUnderStatement : Prop :=
  ∀ {I : Type} [Fintype I], DualFacts I →
    ∀ g : (I → ℝ) → ℝ, KernelFacts g → Dominated g → LaplaceFacts g

def StSmBootstrapStatement : Prop :=
  ∀ (I : Type) [Fintype I],
    (∀ g : (I → ℝ) → ℝ, Growth g → ∀ v, Growth (Sm.insert v g)) →
    (∀ g : (I → ℝ) → ℝ, Growth g → LaplaceFacts g) →
    ∀ g : (I → ℝ) → ℝ, Growth g → ContDiff ℝ ∞ (laplace g)

def StSmLaplaceStatement : Prop :=
  GaussianStatement → ∀ {I : Type} [Fintype I] (g : (I → ℝ) → ℝ),
    Growth g → LaplaceFacts g ∧ ContDiff ℝ ∞ (laplace g)

def StSmExponentsStatement : Prop :=
  ∀ {I : Type} [Fintype I] (a v : I → ℝ), Exponents a v

def StSmCharStatement : Prop :=
  GaussianStatement → ∀ {I : Type} [Fintype I] (a : I → ℝ),
    (∀ v, Exponents a v) → CharIdentity a

def StSmShiftLawStatement : Prop :=
  ∀ {I : Type} [Fintype I] (a : I → ℝ), CharIdentity a → ShiftLaw a

def StSmTranslateStatement : Prop :=
  ∀ {I : Type} [Fintype I] (q : ℝ) (g : (I → ℝ) → ℝ),
    Growth g → (∀ a : I → ℝ, ShiftLaw a) →
    (∀ x, Integrable (Sm.kernel g x) (iid I).toMeasure) →
    ∀ h, Integrable (fun y => g (q • h + y)) (iid I).toMeasure ∧
      (∫ y, g (q • h + y) ∂(iid I).toMeasure) = Sm.tilted q g h

def StSmTiltStatement : Prop :=
  ∀ {I : Type} [Fintype I] (q : ℝ) (g : (I → ℝ) → ℝ),
    LaplaceFacts g → ContDiff ℝ ∞ (laplace g) →
    ContDiff ℝ ∞ (Sm.tilted q g) ∧
    ∀ v, Integrable (fun y => lin v y * g y) (iid I).toMeasure ∧
      fderiv ℝ (Sm.tilted q g) 0 v =
      q * ∫ y, lin v y * g y ∂(iid I).toMeasure

def StSmTransportStatement : Prop :=
  ∀ {I : Type} [Fintype I] (H : (I → ℝ) → ℝ)
    (T : (I → ℝ) → (I → ℝ) → ℝ),
    (∀ w h, H (w + h) = T w h) → (∀ w, ContDiff ℝ ∞ (T w)) →
    ContDiff ℝ ∞ H ∧ ∀ w v, fderiv ℝ H w v = fderiv ℝ (T w) 0 v

def StSmAngleStatement : Prop :=
  ∀ θ ∈ Ioc (0 : ℝ) 1, 0 < Real.sin θ ∧ 0 < ratio θ ∧ ratio θ ≤ θ⁻¹

def StSmSliceStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    Measurable (Function.uncurry f) → Bdd f →
    Bdd (stSmooth Z θ f) ∧ ∀ w σ, Growth (slice Z θ f w σ) ∧
      Integrable (fun y => slice Z θ f w σ y ^ 2) (μ d L)

def StSmSupportStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    0 < Real.sin θ → Measurable (Function.uncurry f) → Bdd f → Uses Z f →
    Uses Z (stSmooth Z θ f) ∧
    ∀ w σ h y, slice Z θ f (w + h) σ y = slice Z θ f w σ (ratio θ • h + y)

def StSmScoreStatement : Prop :=
  GaussianStatement → ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    0 < Real.sin θ → Measurable (Function.uncurry f) → Bdd f → Uses Z f →
    Uses Z (stSmooth Z θ f) ∧ Bdd (stSmooth Z θ f) ∧ Score Z θ f

def StSmMomentStatement : Prop :=
  GaussianStatement → ∀ (I : Type) [Fintype I] (v : I → ℝ),
    Integrable (lin v) (iid I).toMeasure ∧ Integrable (fun y => lin v y ^ 2) (iid I).toMeasure ∧
    (∫ y, lin v y ^ 2 ∂(iid I).toMeasure) = sqNorm v

def StSmCauchyStatement : Prop :=
  ∀ {I : Type} [Fintype I] (g : (I → ℝ) → ℝ) (v : I → ℝ),
    Measurable g → Integrable (fun y => g y ^ 2) (iid I).toMeasure →
    Integrable (fun y => lin v y ^ 2) (iid I).toMeasure →
    (∫ y, lin v y ^ 2 ∂(iid I).toMeasure) = sqNorm v →
    Integrable (fun y => lin v y * g y) (iid I).toMeasure ∧
    (∫ y, lin v y * g y ∂(iid I).toMeasure) ^ 2 ≤
      sqNorm v * ∫ y, g y ^ 2 ∂(iid I).toMeasure

def StSmMaxStatement : Prop :=
  ∀ {d : Dim} {L : Side} (f : Obs d L), Measurable (Function.uncurry f) → Bdd f →
    Measurable (mx f) ∧ (∃ B : ℝ, ∀ w, mx f w ^ 2 ≤ B) ∧
    (∀ w σ, f w σ ^ 2 ≤ mx f w ^ 2) ∧ Integrable (fun w => mx f w ^ 2) (μ d L)

def StSmMajorantStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    Measurable (mx f) → (∃ B : ℝ, ∀ w, mx f w ^ 2 ≤ B) →
    Measurable (majorant Z θ f) ∧ (∃ B : ℝ, ∀ w, majorant Z θ f w ≤ B) ∧
    (∀ w, 0 ≤ majorant Z θ f w) ∧
    ∀ w, Integrable (fun y => mx f (rot Z θ w y) ^ 2) (μ d L)

def StSmDirectionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    Score Z θ f → (∀ w σ, f w σ ^ 2 ≤ mx f w ^ 2) →
    ∀ w σ v, Integrable (fun y => slice Z θ f w σ y ^ 2) (μ d L) →
      Integrable (fun y => mx f (rot Z θ w y) ^ 2) (μ d L) →
      (∫ y, lin v y * slice Z θ f w σ y ∂μ d L) ^ 2 ≤
        sqNorm v * (∫ y, slice Z θ f w σ y ^ 2 ∂μ d L) →
      (fderiv ℝ (fun u => stSmooth Z θ f u σ) w v) ^ 2 ≤ sqNorm v * majorant Z θ f w

def StSmEnergyStatement : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (g : (I → ℝ) → ℝ) (x : I → ℝ) (b : ℝ),
    0 ≤ b → (∀ v, (fderiv ℝ g x v) ^ 2 ≤ sqNorm v * b) → energyGrad g x ≤ b

def StSmRegularStatement : Prop :=
  GaussianStatement → ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    Measurable (Function.uncurry f) → Bdd f → Bdd (stSmooth Z θ f) → Score Z θ f →
    Regular (stSmooth Z θ f) (majorant Z θ f)

def StSmAverageStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    Measurable (mx f) → Integrable (fun w => mx f w ^ 2) (μ d L) →
    MeasurePreserving (fun x : W d L × W d L => (rot Z θ x.1 x.2, companion Z θ x.1 x.2))
      ((μ d L).prod (μ d L)) ((μ d L).prod (μ d L)) →
    Integrable (majorant Z θ f) (μ d L) ∧
    (∫ w, majorant Z θ f w ∂μ d L) = ratio θ ^ 2 * ∫ w, mx f w ^ 2 ∂μ d L

def StSmRootStatement : Prop :=
  ∀ θ A B : ℝ, 0 < ratio θ → ratio θ ≤ θ⁻¹ → A = ratio θ ^ 2 * B →
    Real.sqrt A ≤ θ⁻¹ * Real.sqrt B

end Parisi
