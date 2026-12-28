module
public import Parisi.Local.Interface

@[expose] public section
noncomputable section

namespace Parisi
open MeasureTheory Contracts Local

def ChainingImageStatement : Prop :=
  ∀ (J T : Type) [Fintype J] [Fintype T] [Nonempty T] (h : T → J → ℝ),
    ∃ (I : Type) (_m : MetricSpace I) (r : I → T), Finite I ∧ Nonempty I ∧
      (∀ v, ∃ i, h (r i) = h v) ∧
      ∀ i j, dist i j ^ 2 = sqNorm (h (r i) - h (r j))

def ChainingRestrictionStatement : Prop :=
  ∀ (Ω T I : Type) [MeasurableSpace Ω] [Fintype T] [Nonempty T] [Fintype I] [Nonempty I]
    (P : Law Ω) (X : T → Ω → ℝ) (r : I → T),
    (∀ v, ∃ i, ∀ᵐ x ∂P.toMeasure, X (r i) x = X v x) →
    Integrable (fun x => ⨆ i, X (r i) x) P.toMeasure →
    (∀ᵐ x ∂P.toMeasure, maxVal (fun v => X v x) = ⨆ i, X (r i) x) ∧
    Integrable (fun x => maxVal (fun v => X v x)) P.toMeasure ∧
    (∫ x, maxVal (fun v => X v x) ∂P.toMeasure) = ∫ x, ⨆ i, X (r i) x ∂P.toMeasure

def ChainingTailStatement : Prop :=
  ∀ (J T I : Type) [Fintype J] [MetricSpace I]
    (P : Law (T → ℝ)) (h : T → J → ℝ) (r : I → T),
    (∀ i j, dist i j ^ 2 = sqNorm (h (r i) - h (r j))) →
    (∀ v w, h v ≠ h w → ∀ t : ℝ, 0 < t →
      P.toMeasure.real {x | t ≤ |x v - x w|} ≤
        2 * Real.exp (-(t ^ 2) / (2 * sqNorm (h v - h w)))) →
    ∀ i j, ∀ t : ℝ, 0 < t →
      P.toMeasure.real {x | t ≤ |x (r i) - x (r j)|} ≤
        2 * Real.exp (-(t ^ 2) / (2 * dist i j ^ 2))

def ChainingMetricStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (J T I : Type) [Fintype J] [Fintype I] [Nonempty I] [MetricSpace I]
    (P : Law (T → ℝ)) (r : I → T) (a : I → J → ℝ),
    (∀ i j, dist i j ^ 2 = sqNorm (a i - a j)) →
    (∀ i, Integrable (fun x => x (r i)) P.toMeasure ∧ (∫ x, x (r i) ∂P.toMeasure) = 0) →
    (∀ i j, ∀ t : ℝ, 0 < t →
      P.toMeasure.real {x | t ≤ |x (r i) - x (r j)|} ≤
        2 * Real.exp (-(t ^ 2) / (2 * dist i j ^ 2))) →
    Integrable (fun x => ⨆ i, x (r i)) P.toMeasure ∧
    Integrable (fun g => ⨆ i, lin (a i) g) (iid J).toMeasure ∧
    (∫ x, ⨆ i, x (r i) ∂P.toMeasure) ≤ C * ∫ g, ⨆ i, lin (a i) g ∂(iid J).toMeasure

def ChainingLiftStatement : Prop := ChainingMetricStatement → ChainingStatement

end Parisi
