module
public import Parisi.Cascade.Data
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.MonomialGgAtMinimum

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.CascadeMarking

variable {T S : Type}

def cut {E : Type} (r : ℕ) (f : ℕ → E) : Fin r → E := fun i => f i.val

def writeMark (r : ℕ) (i : ℕ) (p : (Fin r → T) × T) (j : Fin r) : T :=
  if j.val = i then p.2 else p.1 j

def sweep : (n : ℕ) → (ℕ → S × T → S) → S → (Fin n → T) → S
  | 0, _, s, _ => s
  | n+1, u, s, y => sweep n (fun i => u (i+1)) (u 0 (s, y 0)) (Fin.tail y)

def prefixCost {r : ℕ} (g : Fin r → T → ℝ) (i : ℕ) (s : Fin r → T) : ℝ :=
  ∑ j : Fin r, if j.val < i then g j (s j) else 0

def SweepStatement : Prop :=
  ∀ (r : ℕ) (T : Type) (s y : Fin r → T), sweep r (writeMark r) s y = y

def ReadCostStatement : Prop :=
  ∀ (r : ℕ) (T : Type) (g : Fin r → T → ℝ) (i : Fin r) (s : Fin r → T) (a : T),
    prefixCost g (i.val+1) (writeMark r i.val (s,a)) = prefixCost g i.val s + g i a

def ReadRecStatement : Prop :=
  ∀ (r : ℕ) (T S : Type) [MeasurableSpace T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (u : ℕ → S × T → S) (F : S → ℝ) (s : S),
    cascadeRecursion r b μ u F s = markRec r (cut r b) (cut r μ) (fun y => F (sweep r u s y))

def MeanBoundStatement : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (ν : Law T) (b : ℝ), b ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (g : T → ℝ), Measurable g → (∀ a, 0 ≤ g a) →
    Integrable (fun a => Real.exp (g a)) ν.toMeasure →
    ∃ C : ℝ, ∀ (K : ℝ) (F : T → ℝ), Measurable F → (∀ a, |F a| ≤ K + g a) →
      Integrable (fun a => Real.exp (b * F a)) ν.toMeasure ∧ |logMean b ν.toMeasure F| ≤ K + C

variable [MeasurableSpace T]

def value (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ) :=
  backwardValue r b μ (writeMark r) X

def nextMoment (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ)
    (i : ℕ) (s : Fin r → T) : Prop :=
  Integrable (fun a => Real.exp (b i * value r b μ X (i+1) (writeMark r i (s,a)))) (μ i).toMeasure

def increment (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ)
    (i : ℕ) (p : (Fin r → T) × T) : ℝ :=
  Real.exp (value r b μ X (i+1) (writeMark r i p) - value r b μ X i p.1)

def StepStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), ValidLevels (cut r b) → Measurable X →
    ∀ (g : Fin r → T → ℝ) (i : Fin r), Measurable (g i) → (∀ a, 0 ≤ g i a) →
    Integrable (fun a => Real.exp (g i a)) (μ i.val).toMeasure →
    ∀ K : ℝ, (∀ s, |value r b μ X (i.val+1) s| ≤ K + prefixCost g (i.val+1) s) →
    ∃ L : ℝ, ∀ s, nextMoment r b μ X i.val s ∧
      |value r b μ X i.val s| ≤ L + prefixCost g i.val s

def PrefixStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), ValidLevels (cut r b) → MarkEnvelope (cut r μ) X →
    ∀ i < r, ∀ s, nextMoment r b μ X i s

def Ready (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ) : Prop :=
  (∀ i, Measurable (value r b μ X i)) ∧
  (∀ i, Measurable (writeMark (T := T) r i)) ∧
  (∀ i, Measurable (increment r b μ X i)) ∧
  (∀ i s, (∫⁻ a, ENNReal.ofReal (increment r b μ X i (s,a) ^ b i) ∂(μ i).toMeasure) = 1) ∧
  (∀ s, value r b μ X 0 s = markRec r (cut r b) (cut r μ) X) ∧
  value r b μ X r = X

def TransitionStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), ValidLevels (cut r b) → MarkEnvelope (cut r μ) X →
    Ready r b μ X

end Parisi.CascadeMarking
