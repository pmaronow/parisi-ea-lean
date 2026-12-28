module

public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

def maximaCenter {Ω T : Type} [MeasurableSpace Ω] (P : Law Ω)
    (F : T → Ω → ℝ) (x : Ω) (v : T) : ℝ :=
  F v x - ∫ y, F v y ∂P.toMeasure

def MaximaCenteredLawStatement : Prop :=
  ConcentrationStatement →
  ∀ (I J T : Type) [Fintype I] [Fintype J] [Fintype T] [Nonempty T]
    (P : Law (I → ℝ)) (F : T → (I → ℝ) → ℝ) (h : T → J → ℝ),
    strongLaw 1 P → (∀ v, ∃ L, 0 ≤ L ∧ lip L (F v)) →
    (∀ v w x y, ((F v x - F w x) - (F v y - F w y)) ^ 2 ≤
      sqNorm (h v - h w) * sqNorm (x - y)) →
    let X := maximaCenter P F
    let Q := P.map X
    Measurable X ∧
    (∀ v, Integrable (F v) P.toMeasure) ∧
    (∀ v, Integrable (fun z => z v) Q.toMeasure ∧ (∫ z, z v ∂Q.toMeasure) = 0) ∧
    (∀ v w, h v = h w → ∀ x, X x v = X x w) ∧
    (∀ v w, h v = h w → ∀ᵐ z ∂Q.toMeasure, z v = z w) ∧
    (∀ v w, h v ≠ h w → ∀ t : ℝ, 0 < t →
      Q.toMeasure.real {z | t ≤ |z v - z w|} ≤
        2 * Real.exp (-(t^2) / (2 * sqNorm (h v - h w)))) ∧
    Integrable maxVal Q.toMeasure ∧
    Integrable (fun x => maxVal (X x)) P.toMeasure ∧
    (∫ x, maxVal (X x) ∂P.toMeasure) = ∫ z, maxVal z ∂Q.toMeasure

def MaximaComparisonStatement : Prop :=
  ChainingStatement → ConcentrationStatement → GaussianStatement →
  ∃ C : ℝ, 0 < C ∧ ∀ (I J T : Type) [Fintype I] [Fintype J] [Fintype T] [Nonempty T]
    (P : Law (I → ℝ)) (F : T → (I → ℝ) → ℝ) (h : T → J → ℝ),
    strongLaw 1 P → (∀ v, ∃ L, 0 ≤ L ∧ lip L (F v)) →
    (∀ v w x y, ((F v x - F w x) - (F v y - F w y)) ^ 2 ≤
      sqNorm (h v - h w) * sqNorm (x - y)) →
    Integrable (fun x => maxVal (maximaCenter P F x)) P.toMeasure ∧
    Integrable (fun g => maxVal (fun v => lin (h v) g)) (iid J).toMeasure ∧
    (∫ x, maxVal (maximaCenter P F x) ∂P.toMeasure) ≤
      C * ∫ g, maxVal (fun v => lin (h v) g) ∂(iid J).toMeasure

end Parisi
