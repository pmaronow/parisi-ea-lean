module
public import Parisi.Model.Public
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section
noncomputable section

namespace Parisi
open MeasureTheory
open scoped ENNReal

def ChainingSupIntegrableStatement : Prop :=
  ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (P : Law Ω) (X : I → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Integrable (X i) P.toMeasure) →
    Measurable (fun x => ⨆ i, X i x) ∧ Integrable (fun x => ⨆ i, X i x) P.toMeasure

def ChainingSupMeanStatement : Prop :=
  ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (P : Law Ω) (X : I → Ω → ℝ),
    (∀ i, Integrable (X i) P.toMeasure) → (∀ i, (∫ x, X i x ∂P.toMeasure) = 0) →
    Integrable (fun x => ⨆ i, X i x) P.toMeasure →
    0 ≤ (∫ x, ⨆ i, X i x ∂P.toMeasure) ∧
    (Subsingleton I → (∫ x, ⨆ i, X i x ∂P.toMeasure) = 0)

def ChainingSupStatement : Prop :=
  ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (P : Law Ω) (X : I → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Integrable (X i) P.toMeasure) →
    (∀ i, (∫ x, X i x ∂P.toMeasure) = 0) →
    Measurable (fun x => ⨆ i, X i x) ∧ Integrable (fun x => ⨆ i, X i x) P.toMeasure ∧
    0 ≤ (∫ x, ⨆ i, X i x ∂P.toMeasure) ∧
    (Subsingleton I → (∫ x, ⨆ i, X i x ∂P.toMeasure) = 0)

def ChainingRealStatement : Prop :=
  ∀ (L M W : ℝ) (Γ : ℝ≥0∞), 0 < L → 0 ≤ W →
    M ≤ 10 * Γ.toReal → Γ ≤ ENNReal.ofReal L * ENNReal.ofReal W →
    M ≤ (10 * L) * W

end Parisi
