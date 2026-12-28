module
public import Parisi.Cascade.Data

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade
open scoped ENNReal
namespace Parisi.CascadeMarking

variable {r : ℕ} {T : Type}

def mass (X : (Fin r → T) → ℝ) (p : Law (Branches r) × Marks r T) : ℝ≥0∞ :=
  ∫⁻ α, ENNReal.ofReal (Real.exp (X (pathMarks α p.2))) ∂p.1.toMeasure

def GoodSection (X : (Fin r → T) → ℝ) (p : Law (Branches r) × Marks r T) : Prop :=
  Integrable (fun α => Real.exp (X (pathMarks α p.2))) p.1.toMeasure ∧
    0 < markedSum X p.1 p.2

def PathLawStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (ν : Fin r → Law T) (α : Branches r),
    MeasurePreserving (pathMarks α) (markLaw ν).toMeasure
      (Measure.pi fun i => (ν i).toMeasure)

def EnvelopeStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (ν : Fin r → Law T) (X : (Fin r → T) → ℝ),
    MarkEnvelope ν X → Integrable (fun y => Real.exp (X y)) (Measure.pi fun i => (ν i).toMeasure)

def MassSectionStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (X : (Fin r → T) → ℝ), Measurable X →
    Measurable (mass X) ∧
    ∀ p : Law (Branches r) × Marks r T, markedSum X p.1 p.2 = (mass X p).toReal ∧
      (mass X p < ∞ → GoodSection X p)

def TonelliStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (W : Law (Law (Branches r))) (ν : Fin r → Law T)
    (X : (Fin r → T) → ℝ), Measurable X → Measurable (mass X) →
    (∀ α : Branches r, MeasurePreserving (pathMarks α) (markLaw ν).toMeasure
      (Measure.pi fun i => (ν i).toMeasure)) →
    Integrable (fun y => Real.exp (X y)) (Measure.pi fun i => (ν i).toMeasure) →
    (∫⁻ p, mass X p ∂W.toMeasure.prod (markLaw ν).toMeasure) ≠ ∞

def SingleSignStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (T : Type) [MeasurableSpace T]
    (ν : Fin r → Law T) (X : (Fin r → T) → ℝ), MarkEnvelope ν X →
    Measurable (fun p : Law (Branches r) × Marks r T => markedSum X p.1 p.2) ∧
    (∀ᵐ p ∂markedLaw m ν, GoodSection X p) ∧
    Integrable (fun p => markedSum X p.1 p.2) (markedLaw m ν)

def InverseStatement : Prop :=
  ∀ (r : ℕ) (T : Type) (X : (Fin r → T) → ℝ) (p : Law (Branches r) × Marks r T),
    GoodSection X p → GoodSection (-X) p →
    (markedSum X p.1 p.2)⁻¹ ≤ markedSum (-X) p.1 p.2

def MomentsStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (T : Type) [MeasurableSpace T]
    (ν : Fin r → Law T) (X : (Fin r → T) → ℝ), MarkEnvelope ν X →
    Measurable (fun p : Law (Branches r) × Marks r T => markedSum X p.1 p.2) ∧
    (∀ᵐ p ∂markedLaw m ν, GoodSection X p) ∧
    Integrable (fun p => markedSum X p.1 p.2) (markedLaw m ν) ∧
    Integrable (fun p => (markedSum X p.1 p.2)⁻¹) (markedLaw m ν)

end Parisi.CascadeMarking
