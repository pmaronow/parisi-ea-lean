module
public import Parisi.CorrelationAlgebra.Statements.Finite

@[expose] public section
noncomputable section
namespace Parisi
open MeasureTheory Parisi.Main

variable {V : Type}

def corrAlgWeight (A : Finset V) (G : Law (Spin V)) (s : Spin A) : ℝ :=
  G.toMeasure.real (cylinder A s)

def corrAlgMean (G : Law (Spin V)) (x : V) : ℝ :=
  ∫ s, sign (s x) ∂G.toMeasure

def corrAlgProduct (x y : V) (c : Pattern) (s : ℕ → Spin V) : ℝ :=
  u s 0 1 x * u s c.labels.1 c.labels.2 y

def corrAlgInner (G : Law (Spin V)) (x y : V) (c : Pattern) : ℝ :=
  ∫ s, corrAlgProduct x y c s ∂(replicas G).toMeasure

def corrAlgRestrictionStatement : Prop :=
  ∀ (V : Type) [Countable V] [DecidableEq V] (A : Finset V) (G : Law (Spin V))
    (f : Spin A → ℝ),
    Integrable (fun s : Spin V => f (fun i => s i.val)) G.toMeasure ∧
    (∫ s, f (fun i => s i.val) ∂G.toMeasure) = ∑ t, corrAlgWeight A G t * f t

def corrAlgTableStatement : Prop :=
  ∀ (V : Type) [Countable V] [DecidableEq V] (A : Finset V) (G : Law (Spin V)),
    (∑ t, corrAlgWeight A G t) = 1 ∧
    (∀ i : A, corrAlgSite (corrAlgWeight A G) i = corrAlgMean G i.val) ∧
    (∀ i j : A, corrAlgPair (corrAlgWeight A G) i j = twoPoint G i.val j.val)

def corrAlgReplicaTestStatement : Prop :=
  ∀ (V : Type) [Countable V] (x y : V) (c : Pattern),
    Measurable (corrAlgProduct x y c) ∧
    ∀ G : Law (Spin V), Integrable (corrAlgProduct x y c) (replicas G).toMeasure ∧
      |corrAlgInner G x y c| ≤ 1

def corrAlgPolynomialStatement : Prop :=
  ∀ (V : Type) [Countable V] (x y : V) (c : Pattern),
    Measurable (fun G : Law (Spin V) =>
      corrAlgValue c (twoPoint G x y) (corrAlgMean G x) (corrAlgMean G y))

def corrAlgLiftStatement : Prop :=
  ∀ (V : Type) [Countable V] [DecidableEq V] (A : Finset V) (i j : A) (c : Pattern),
    Continuous (fun G : Law (Spin V) => corrAlgInner G i.val j.val c) ∧
    ∀ G : Law (Spin V),
      corrAlgInner G i.val j.val c = corrAlgFiniteMixed (corrAlgWeight A G) c i j

def corrAlgFixedStatement : Prop :=
  ∀ (V : Type) [Countable V] (x y : V),
    (∀ c : Pattern, Continuous (fun G : Law (Spin V) => corrAlgInner G x y c) ∧
      ∀ G : Law (Spin V), corrAlgInner G x y c =
        corrAlgValue c (twoPoint G x y) (corrAlgMean G x) (corrAlgMean G y)) ∧
    ∀ G : Law (Spin V), truncated G x y ^ 2 =
      corrAlgInner G x y .same - 2 * corrAlgInner G x y .share + corrAlgInner G x y .separate

def corrAlgIntegrableStatement : Prop :=
  ∀ (V : Type) [Countable V] (P : Ensemble V) (x y : V) (c : Pattern),
    (∀ G : Law (Spin V), Integrable (corrAlgProduct x y c) (replicas G).toMeasure) ∧
    Measurable (fun G : Law (Spin V) => corrAlgInner G x y c) ∧
    Integrable (fun G => corrAlgInner G x y c) P.toMeasure

def corrAlgAveragedStatement : Prop :=
  ∀ (V : Type) [Countable V] (P : Ensemble V) (x y : V),
    Integrable (fun G => twoPoint G x y ^ 2) P.toMeasure ∧
    Integrable (fun G => truncated G x y ^ 2) P.toMeasure ∧
    (∫ G, twoPoint G x y ^ 2 ∂P.toMeasure) = mixed P x y .same ∧
    corrSq P x y = mixed P x y .same - 2 * mixed P x y .share + mixed P x y .separate

end Parisi
