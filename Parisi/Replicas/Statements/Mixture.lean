module
public import Parisi.Replicas.Statements.Continuity
public import Parisi.Replicas.Statements.Observables

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def RepPushStatement : Prop :=
  ∀ (V : Type) [Countable V] (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] (f : (ℕ → Spin V) → Y), Continuous f →
    Measurable (fun G : Law (Spin V) => (replicas G).map f) ∧
    Continuous (fun G : Law (Spin V) => (replicas G).map f)

def RepConditionalStatement : Prop :=
  ∀ (V : Type) [Countable V] (A : Window V),
    Measurable (conditional A) ∧ Continuous (conditional A)

def repTuple {V : Type} {k : ℕ} (A : Fin k → Window V) (σ : ℕ → Spin V) (i : Fin k) : Arr :=
  window (A i) σ

def repDraw {V : Type} {k : ℕ} (A : Fin k → Window V) (G : Law (Spin V)) : Law (Fin k → Arr) :=
  (replicas G).map (repTuple A)

def RepDrawStatement : Prop :=
  ∀ (V : Type) [Countable V] (k : ℕ) (A : Fin k → Window V),
    Measurable (repTuple A) ∧ Measurable (repDraw A) ∧ Continuous (repDraw A)

def RepBindStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (P : Law X)
    (K : X → Law Y), Measurable K → ∀ f : Y → ℝ, Measurable f →
    Integrable f (P.toMeasure.bind fun x => (K x).toMeasure) →
    Measurable (fun x => ∫ y, f y ∂(K x).toMeasure) ∧
    Integrable (fun x => ∫ y, f y ∂(K x).toMeasure) P.toMeasure ∧
    (∫ y, f y ∂(P.toMeasure.bind fun x => (K x).toMeasure)) =
      ∫ x, ∫ y, f y ∂(K x).toMeasure ∂P.toMeasure

def RepReadStatement : Prop :=
  ∀ (V : Type) [Countable V] (k : ℕ) (A : Fin k → Window V), Measurable (repTuple A) →
    ∀ (f : C(Fin k → Arr, ℝ)) (G : Law (Spin V)),
      Integrable f (repDraw A G).toMeasure ∧
      Integrable (fun σ => f (repTuple A σ)) (replicas G).toMeasure ∧
      (∫ R, f R ∂(repDraw A G).toMeasure) = jointEvaluation A f G

def RepMassStatement : Prop :=
  ∀ (V : Type) [Countable V] (k : ℕ) (A : Fin k → Window V) (P : Ensemble V),
    IsProbabilityMeasure (windowJoint A P)

def RepJointStatement : Prop :=
  ∀ (V : Type) [Countable V] (k : ℕ) (A : Fin k → Window V) (P : Ensemble V),
    IsProbabilityMeasure (windowJoint A P) ∧
    ∀ f : C(Fin k → Arr, ℝ), Continuous (jointEvaluation A f) ∧
      Measurable (jointEvaluation A f) ∧ Integrable (jointEvaluation A f) P.toMeasure ∧
      Integrable f (windowJoint A P) ∧
      (∫ R, f R ∂windowJoint A P) = average P (fun σ => f fun i => window (A i) σ)

def RepMixtureStatement : Prop :=
  RepConditionalStatement ∧ RepJointStatement

end Parisi
