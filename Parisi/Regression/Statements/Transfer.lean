module
public import Parisi.Regression.Statements.Sampling

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

variable {C : Radius} {V E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def regNested (p : Parameters) (s : RegSite C) (f : RegMark s.U → E) : Prop :=
  let Y := fun x τ => f (regOldMap p s (x, τ))
  let Z := fun x => (replicas (regTilt p s x)).toMeasure
  let m := fun z g => ∫ τ, ‖Y (z,g) τ‖ ∂Z (z,g)
  (∀ x, Integrable (Y x) (Z x)) ∧
    (∀ z, Integrable (m z) (iid s.U).toMeasure) ∧
    Integrable (fun z => ∫ g, m z g ∂(iid s.U).toMeasure) (iid (Features s.U)).toMeasure

def regBefore (p : Parameters) (s : RegSite C) (f : RegMark s.U → E) :=
  ∫ z, ∫ g, ∫ τ, f (regOldMap p s ((z,g),τ))
    ∂(replicas (regTilt p s (z,g))).toMeasure ∂(iid s.U).toMeasure ∂(iid (Features s.U)).toMeasure

def regAfter (p : Parameters) (s : RegSite C) (f : RegMark s.U → E) (x : RegObs s.U) :=
  ∫ z, f (regNewMap p s (x,z)) ∂(iid s.U).toMeasure

def regLift (p : Parameters) (s : RegSite C) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : RegMark s.U → E), StronglyMeasurable f → regNested p s f →
      Integrable (f ∘ regNewMap p s) (regFresh p s) ∧
      Integrable (regAfter p s f) (regLaw p s) ∧
      regBefore p s f = ∫ x, regAfter p s f x ∂regLaw p s

def regOne (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : Law (Spin V)) (a : ℕ) (f : Spin V → ℝ),
    Integrable (fun τ => f (τ a)) (replicas G).toMeasure ∧
    (∫ τ, f (τ a) ∂(replicas G).toMeasure) = ∑ σ, G.toMeasure.real {σ} * f σ

def RegOneStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], regOne V

def RegOldFubiniStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regSampling (regBase s.U) (regTilt p s) → Measurable (regOldMap p s) →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : RegMark s.U → E), StronglyMeasurable f → regNested p s f →
      Integrable (f ∘ regOldMap p s) (regOriginal p s) ∧
      regBefore p s f = ∫ y, f (regOldMap p s y) ∂regOriginal p s

def RegChangeImageStatement : Prop :=
  ∀ (X Y Z E : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (ν : Measure Y) (u : X → Z) (v : Y → Z) (f : Z → E),
    Measurable u → Measurable v → StronglyMeasurable f → μ.map u = ν.map v →
    Integrable (f ∘ u) μ → Integrable (f ∘ v) ν ∧
      (∫ x, f (u x) ∂μ) = ∫ y, f (v y) ∂ν

def RegNewFubiniStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), IsProbabilityMeasure (regLaw p s) →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : RegMark s.U → E), Integrable (f ∘ regNewMap p s) (regFresh p s) →
      Integrable (regAfter p s f) (regLaw p s) ∧
      (∫ y, f (regNewMap p s y) ∂regFresh p s) = ∫ x, regAfter p s f x ∂regLaw p s

def RegLiftStatement : Prop :=
  ReplicasStatement → ShiftedFieldsStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C), regLift p s

end Parisi
