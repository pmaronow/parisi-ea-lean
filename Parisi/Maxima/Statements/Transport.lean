module

public import Parisi.Maxima.Statements.Comparison

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

def MaximaLipContinuousStatement : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ), lip L f → Continuous f

def MaximaProjectionStatement : Prop :=
  ∀ (Ω T : Type) [MeasurableSpace Ω] (P : Law Ω) (F : T → Ω → ℝ),
    Measurable (maximaCenter P F) → (∀ v, Integrable (F v) P.toMeasure) →
    let Q := P.map (maximaCenter P F)
    ∀ v, Integrable (fun z => z v) Q.toMeasure ∧ (∫ z, z v ∂Q.toMeasure) = 0

def MaximaFiniteMaxStatement : Prop :=
  ∀ (Ω T : Type) [MeasurableSpace Ω] [Fintype T] [Nonempty T]
    (P : Law Ω) (X : Ω → T → ℝ), Measurable X →
    (∀ v, Integrable (fun x => X x v) P.toMeasure) →
    Measurable (maxVal (I := T)) ∧ Integrable (fun x => maxVal (X x)) P.toMeasure

def MaximaGaussianLinearStatement : Prop :=
  GaussianStatement → ∀ (J : Type) [Fintype J] (a : J → ℝ),
    Measurable (lin a) ∧ Integrable (lin a) (iid J).toMeasure

def MaximaTransportStatement : Prop :=
  ConcentrationStatement →
  ∀ (I T : Type) [Fintype I] [Fintype T] [Nonempty T]
    (P : Law (I → ℝ)) (F : T → (I → ℝ) → ℝ),
    strongLaw 1 P → (∀ v, ∃ L, 0 ≤ L ∧ lip L (F v)) →
    let X := maximaCenter P F
    let Q := P.map X
    Measurable X ∧
    (∀ v, Integrable (F v) P.toMeasure) ∧
    (∀ v, Integrable (fun z => z v) Q.toMeasure ∧ (∫ z, z v ∂Q.toMeasure) = 0) ∧
    Integrable maxVal Q.toMeasure ∧
    Integrable (fun x => maxVal (X x)) P.toMeasure ∧
    (∫ x, maxVal (X x) ∂P.toMeasure) = ∫ z, maxVal z ∂Q.toMeasure

def MaximaWidthStatement : Prop :=
  GaussianStatement → ∀ (J T : Type) [Fintype J] [Fintype T] [Nonempty T] (h : T → J → ℝ),
    Integrable (fun g => maxVal (fun v => lin (h v) g)) (iid J).toMeasure

end Parisi
