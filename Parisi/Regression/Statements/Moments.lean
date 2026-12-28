module
public import Parisi.Regression.Statements.Fluctuation

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {C : Radius} {V : Type}

def regMGF (I : Type) [Fintype I] : Prop :=
  ∀ b : I → ℝ, Integrable (fun z => Real.exp (lin b z)) (iid I).toMeasure ∧
    (∫ z, Real.exp (lin b z) ∂(iid I).toMeasure) = Real.exp (sqNorm b / 2)

def regCost (p : Parameters) (C : Radius) (q : ℝ) :=
  Real.exp ((|q| + 2)^2 * regT p C / 2)

def regTailBound (p : Parameters) (C : Radius) := 2 * Real.exp (18 * regT p C)
def regTails (x : ℝ) := Real.exp (4*x) + Real.exp (-4*x)

def regExpMark [Fintype V] (q : ℝ) (a : ℕ) (y : RegMark V) :=
  Real.exp (q * regY y.1 (y.2 a))

def regW (p : Parameters) (s : RegSite C) (z : Noise s.U) (σ : Spin s.U) :=
  (regG (regPlain p s) z).toMeasure.real {σ}

def regDouble (p : Parameters) (s : RegSite C) (q : ℝ) (σ τ : Spin s.U) (g : s.U → ℝ) :=
  Real.exp ((1+q) * incident p s.D.K s.i g σ - incident p s.D.K s.i g τ)

def regDenom (p : Parameters) (s : RegSite C) (z : Noise s.U) (g : s.U → ℝ) :=
  ∑ σ, regW p s z σ * Real.exp (incident p s.D.K s.i g σ)

def regSection (p : Parameters) (s : RegSite C) (q : ℝ) (a : ℕ) (x : RegInput s.U) :=
  ∫ τ, regExpMark q a (regOldMap p s (x, τ)) ∂(replicas (regTilt p s x)).toMeasure

def regExpFacts (p : Parameters) (s : RegSite C) (q : ℝ) (a : ℕ) : Prop :=
  Integrable (fun x => Real.exp (q * regM p s a x)) (regLaw p s) ∧
  (∫ x, Real.exp (q * regM p s a x) ∂regLaw p s) ≤ regCost p C q

def regMoments (p : Parameters) (s : RegSite C) : Prop :=
  |regCenter p s| ≤ regTailBound p C ∧
    ∀ a, Integrable (fun x => regTails (regM p s a x)) (regLaw p s) ∧
      (∫ x, regTails (regM p s a x) ∂regLaw p s) ≤ regTailBound p C

def RegRealMGFStatement : Prop :=
  GaussianStatement → ∀ (V : Type) [Fintype V], regMGF V

def RegPairMGFStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), regRowFacts p s → regMGF s.U →
    ∀ (q : ℝ) (σ τ : Spin s.U), Integrable (regDouble p s q σ τ) (iid s.U).toMeasure ∧
      (∫ g, regDouble p s q σ τ g ∂(iid s.U).toMeasure) ≤ regCost p C q

def RegTiltRatioStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (z : Noise s.U) (g : s.U → ℝ),
    (∑ σ, regW p s z σ) = 1 ∧ 0 < regDenom p s z g ∧
    ∀ σ, (regTilt p s (z,g)).toMeasure.real {σ} =
      regW p s z σ * Real.exp (incident p s.D.K s.i g σ) / regDenom p s z g

def RegInverseStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w y : I → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    1 ≤ (∑ i, w i * Real.exp (y i)) * (∑ i, w i * Real.exp (-y i))

def RegTiltMajorantStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (q : ℝ) (a : ℕ) (z : Noise s.U) (g : s.U → ℝ),
    regOne s.U → 0 < regDenom p s z g →
    (∀ σ, (regTilt p s (z,g)).toMeasure.real {σ} =
      regW p s z σ * Real.exp (incident p s.D.K s.i g σ) / regDenom p s z g) →
    1 ≤ regDenom p s z g *
      (∑ σ, regW p s z σ * Real.exp (-incident p s.D.K s.i g σ)) →
    regSection p s q a (z,g) ≤
      ∑ σ, ∑ τ, regW p s z σ * regW p s z τ * regDouble p s q σ τ g

def RegDoubleAverageStatement : Prop :=
  ∀ (I X : Type) [Fintype I] [MeasurableSpace X] (μ : Measure X)
    (w : I → ℝ) (f : I → I → X → ℝ) (B : ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i j, Integrable (f i j) μ ∧ (∫ x, f i j x ∂μ) ≤ B) →
    let h := fun x => ∑ i, ∑ j, w i * w j * f i j x
    Integrable h μ ∧ (∫ x, h x ∂μ) ≤ B

def RegExpMeasurableStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regSampling (regBase s.U) (regTilt p s) → ∀ (q : ℝ) (a : ℕ),
    StronglyMeasurable (regExpMark (V := s.U) q a) ∧
    StronglyMeasurable (regSection p s q a) ∧ Measurable (regM p s a)

def RegNestedExpStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (q : ℝ) (a : ℕ), regOne s.U →
    StronglyMeasurable (regSection p s q a) →
    (∀ z, Integrable (fun g => regSection p s q a (z,g)) (iid s.U).toMeasure ∧
      (∫ g, regSection p s q a (z,g) ∂(iid s.U).toMeasure) ≤ regCost p C q) →
    regNested p s (regExpMark q a) ∧ regBefore p s (regExpMark q a) ≤ regCost p C q

def RegResidualJensenStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), regMGF s.U →
    (∀ (x : RegObs s.U) z a, regY (regJ p s x.1 z) (x.2 a) = regM p s a x +
      ∑ j, regSD p s j * sign (x.2 a j) * z j) →
    ∀ (q : ℝ) (a : ℕ) (x : RegObs s.U),
      Real.exp (q * regM p s a x) ≤ regAfter p s (regExpMark q a) x

def RegTailsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), regFluctuation p s →
    (∀ q a, regExpFacts p s q a) → regMoments p s

def RegSectionBoundStatement : Prop :=
  GaussianStatement → ReplicasStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C) (q : ℝ) (a : ℕ) (z : Noise s.U),
    Integrable (fun g => regSection p s q a (z,g)) (iid s.U).toMeasure ∧
    (∫ g, regSection p s q a (z,g) ∂(iid s.U).toMeasure) ≤ regCost p C q

def RegExpMeanStatement : Prop :=
  GaussianStatement → ReplicasStatement → ShiftedFieldsStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C) (q : ℝ) (a : ℕ), regExpFacts p s q a

def RegMomentsStatement : Prop :=
  GaussianStatement → ReplicasStatement → ShiftedFieldsStatement → GaugeStatement →
    BrascampStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C), regMoments p s

end Parisi
