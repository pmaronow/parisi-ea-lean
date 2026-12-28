module
public import Parisi.CascadeMarking.Statements.Ratio
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade Parisi.Contracts
namespace Parisi.CascadeMarking

def PackingStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ), ∃ P : Packing r b, CarriesWeights P

def ChangeLawStatement : Prop :=
  ∀ (A B C : Type) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ρ : Measure A) (σ : Measure B) (τ : Measure C) (f : A → B) (g : A → C),
    MeasurePreserving f ρ σ → MeasurePreserving g ρ τ →
    ∀ (F : B → ℝ) (G : C → ℝ), Measurable F → Integrable G τ →
    (∀ᵐ a ∂ρ, G (g a) = F (f a)) →
    Integrable F σ ∧ (∫ y, F y ∂σ) = ∫ z, G z ∂τ

def ProjectStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (b : ℕ → ℝ) (μ : ℕ → Law T),
    Measurable (weights (cut r b)) →
    MeasurePreserving (project r b) (source r b μ) (markedLaw (cut r b) (cut r μ))

def Evaluates {r : ℕ} {T : Type} [MeasurableSpace T] (m : Fin r → ℝ) (ν : Fin r → Law T)
    (X : (Fin r → T) → ℝ) : Prop :=
  Integrable (fun p => Real.log (markedSum X p.1 p.2)) (markedLaw m ν) ∧
    (∫ p, Real.log (markedSum X p.1 p.2) ∂markedLaw m ν) = markRec r m ν X

def ExtendedLogStatement : Prop :=
  PoissonWeightsStatement →
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), ValidLevels (cut r b) → MarkEnvelope (cut r μ) X →
    Measurable (fun p : Law (Branches r) × Marks r T => markedSum X p.1 p.2) →
    (∀ᵐ p ∂markedLaw (cut r b) (cut r μ), GoodSection X p) →
    Evaluates (cut r b) (cut r μ) X

def EmptyLogStatement : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (m : Fin 0 → ℝ) (ν : Fin 0 → Law T) (X : (Fin 0 → T) → ℝ),
    Evaluates m ν X

def LogStatement : Prop :=
  PoissonWeightsStatement →
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    ∀ (T : Type) [MeasurableSpace T] (ν : Fin r → Law T) (X : (Fin r → T) → ℝ),
      MarkEnvelope ν X →
      Measurable (fun p : Law (Branches r) × Marks r T => markedSum X p.1 p.2) →
      (∀ᵐ p ∂markedLaw m ν, GoodSection X p) → Evaluates m ν X

end Parisi.CascadeMarking
