module
public import Parisi.Regression.Statements.Transfer

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

variable {C : Radius}

def regCenter (p : Parameters) (s : RegSite C) :=
  ∫ x, regM p s 0 x ∂regLaw p s

def regGauge {V : Type} (a : ℕ) (x : RegObs V) := gaugeNoise (x.2 a) x.1

def regFluctuation (p : Parameters) (s : RegSite C) : Prop :=
  ∀ a, Integrable (regM p s a) (regLaw p s) ∧
    (∫ x, regM p s a x ∂regLaw p s) = regCenter p s ∧
    Integrable (fun x => (regM p s a x - regCenter p s)^2) (regLaw p s) ∧
    (∫ x, (regM p s a x - regCenter p s)^2 ∂regLaw p s) ≤ regD p * regB s

def regGaugeFacts (p : Parameters) (s : RegSite C) : Prop :=
  ∃ P : Law (Noise s.U), strongLaw 1 P ∧
    ∀ a, Measurable (regGauge (V := s.U) a) ∧
      (regLaw p s).map (regGauge a) = P.toMeasure

def RegGaugeImageStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Noise V),
    regSampling (iid (Features V)).toMeasure (regG A) → regOne V →
    (∀ z σ, (regG A z).toMeasure.real {σ} = spinWeight A z σ) →
    ∀ (P : Law (Noise V)),
    (∀ f : Noise V → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      (∫ z, ∑ σ, spinWeight A z σ * f (gaugeNoise σ z) ∂(iid (Features V)).toMeasure) =
        ∫ z, f z ∂P.toMeasure) →
    ∀ a, Measurable (regGauge (V := V) a) ∧ (regQ A).map (regGauge a) = P.toMeasure

def RegLinearLipStatement : Prop :=
  ∀ (I : Type) [Fintype I] (u : I → ℝ),
    Measurable (lin u) ∧ lip (Real.sqrt (sqNorm u)) (lin u)

def RegCentralSquareStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P : Law X) (f : X → ℝ),
    Measurable f → Integrable (fun x => f x ^ 2) P.toMeasure →
    Integrable f P.toMeasure ∧
    Integrable (fun x => (f x - ∫ y, f y ∂P.toMeasure)^2) P.toMeasure ∧
    (∫ x, (f x - ∫ y, f y ∂P.toMeasure)^2 ∂P.toMeasure) = varOf P f

def RegPullSquareStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (P : Law (Noise s.U)),
    (∀ a, Measurable (regGauge (V := s.U) a) ∧ (regLaw p s).map (regGauge a) = P.toMeasure) →
    let f := lin (regSlope p s)
    Measurable f → Integrable f P.toMeasure →
    Integrable (fun x => (f x - ∫ y, f y ∂P.toMeasure)^2) P.toMeasure →
    (∫ x, (f x - ∫ y, f y ∂P.toMeasure)^2 ∂P.toMeasure) ≤ regD p * regB s →
    regFluctuation p s

def RegGaugeStatement : Prop :=
  ReplicasStatement → GaugeStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C), regGaugeFacts p s

def RegLinearVarianceStatement : Prop :=
  BrascampStatement → ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ))
    (u : I → ℝ), strongLaw 1 P →
    Measurable (lin u) ∧ Integrable (lin u) P.toMeasure ∧
    Integrable (fun x => (lin u x - ∫ y, lin u y ∂P.toMeasure)^2) P.toMeasure ∧
    (∫ x, (lin u x - ∫ y, lin u y ∂P.toMeasure)^2 ∂P.toMeasure) ≤ sqNorm u

def RegFluctuationStatement : Prop :=
  ReplicasStatement → GaugeStatement → BrascampStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C), regFluctuation p s

end Parisi
