module
public import Parisi.ShiftedFields.Statements.Scalar

@[expose] public section
noncomputable section
open MeasureTheory InformationTheory
namespace Parisi
open Local

abbrev sfFields {I : Type} [Fintype I] (w : I → ℝ) : Measure (I → ℝ) :=
  Measure.pi fun i => sfNormal (w i)

def sfScale {I : Type} (w z : I → ℝ) : I → ℝ := fun i => Real.sqrt (w i) * z i

def sfScaleLawStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℝ), (∀ i, 0 ≤ w i) →
    Measurable (sfScale w) ∧ (iid I).toMeasure.map (sfScale w) = sfFields w

def sfScaledMeanStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℝ), (∀ i, 0 ≤ w i) →
    ∀ (f : (I → ℝ) → ℝ) (M : ℝ), Measurable f → 0 ≤ M → (∀ x, |f x| ≤ M) →
      Integrable (fun z => f (sfScale w z)) (iid I).toMeasure ∧ Integrable f (sfFields w) ∧
      scaledMean w f = ∫ x, f x ∂sfFields w

def sfKLEquivStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    klDiv (P.map e) (Q.map e) = klDiv P Q

def sfKLBinaryStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w v : I → ℝ) (a b : ℝ),
    klDiv ((sfFields w).prod (sfNormal a)) ((sfFields v).prod (sfNormal b)) =
      klDiv (sfFields w) (sfFields v) + klDiv (sfNormal a) (sfNormal b)

def sfKLReindexStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (e : I ≃ J) (w v : J → ℝ),
    klDiv (sfFields w) (sfFields v) =
      klDiv (sfFields (w ∘ e)) (sfFields (v ∘ e))

def sfKLStepStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w v : Option I → ℝ),
    klDiv (sfFields w) (sfFields v) =
      klDiv (sfFields (w ∘ some)) (sfFields (v ∘ some)) +
        klDiv (sfNormal (w none)) (sfNormal (v none))

def sfProductKLStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w v : I → ℝ),
    klDiv (sfFields w) (sfFields v) = ∑ i, klDiv (sfNormal (w i)) (sfNormal (v i))

def sfEntropySumStatement : Prop :=
  ∀ (I : Type) [Fintype I] (γ : ℝ) (v : I → ℝ), 0 < γ → (∀ i, 0 ≤ v i) →
    klDiv (sfFields (fun i => γ + v i)) (sfFields (fun _ : I => γ)) =
      ∑ i, ENNReal.ofReal (sfCost γ (v i))

def sfEntropyStatement : Prop :=
  ∀ (I : Type) [Fintype I] (γ : ℝ) (v : I → ℝ), 0 < γ → (∀ i, 0 ≤ v i) →
    klDiv (sfFields (fun i => γ + v i)) (sfFields (fun _ : I => γ)) ≤
      ENNReal.ofReal (sqNorm v / (4 * γ ^ 2))

end Parisi
