module

public import Parisi.Maxima.Statements.Comparison

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

def MaximaDifferenceStatement : Prop :=
  ∀ (Ω T : Type) [MeasurableSpace Ω] (P : Law Ω) (F : T → Ω → ℝ) (v w : T),
    Integrable (F v) P.toMeasure → Integrable (F w) P.toMeasure →
    let X := maximaCenter P F
    let f := fun x => F v x - F w x
    (∀ x, X x v - X x w = f x - ∫ y, f y ∂P.toMeasure) ∧
    ((∀ x y, (f x - f y)^2 ≤ 0) → ∀ x, X x v = X x w)

def MaximaPushEventsStatement : Prop :=
  ∀ (Ω T : Type) [MeasurableSpace Ω] (P : Law Ω) (X : Ω → T → ℝ),
    Measurable X → ∀ v w : T,
    let Q := P.map X
    ((∀ x, X x v = X x w) → ∀ᵐ z ∂Q.toMeasure, z v = z w) ∧
    ∀ t : ℝ, Q.toMeasure.real {z | t ≤ |z v - z w|} =
      P.toMeasure.real {x | t ≤ |X x v - X x w|}

def MaximaPositiveLipStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (a b : J → ℝ) (f : (I → ℝ) → ℝ),
    a ≠ b → (∀ x y, (f x - f y)^2 ≤ sqNorm (a - b) * sqNorm (x - y)) →
    let D := Real.sqrt (sqNorm (a - b))
    0 < D ∧ D^2 = sqNorm (a - b) ∧ lip D f

def MaximaIncrementsStatement : Prop :=
  ConcentrationStatement →
  ∀ (I J T : Type) [Fintype I] [Fintype J]
    (P : Law (I → ℝ)) (F : T → (I → ℝ) → ℝ) (h : T → J → ℝ),
    strongLaw 1 P → Measurable (maximaCenter P F) →
    (∀ v, Integrable (F v) P.toMeasure) →
    (∀ v w x y, ((F v x - F w x) - (F v y - F w y)) ^ 2 ≤
      sqNorm (h v - h w) * sqNorm (x - y)) →
    let X := maximaCenter P F
    let Q := P.map X
    (∀ v w, h v = h w → ∀ x, X x v = X x w) ∧
    (∀ v w, h v = h w → ∀ᵐ z ∂Q.toMeasure, z v = z w) ∧
    ∀ v w, h v ≠ h w → ∀ t : ℝ, 0 < t →
      Q.toMeasure.real {z | t ≤ |z v - z w|} ≤
        2 * Real.exp (-(t^2) / (2 * sqNorm (h v - h w)))

end Parisi
