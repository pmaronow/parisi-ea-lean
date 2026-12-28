module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory

private theorem drawTest_measurable {n : ℕ} {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    (hD : Measurable (Parisi.FiniteRecursion.draws (X := ℝ) n)) :
    Measurable fun ν : Parisi.Law ℝ => Parisi.FiniteRecursion.draws n ν s :=
  (Measure.measurable_coe hs).comp hD

private theorem mixture_toMeasure {r : ℕ} (p : Parisi.Parameters) (m : Fin r → ℝ)
    (q : Parisi.FiniteRecursion.Grid r) :
    (Parisi.FiniteRecursion.mixture p m q).toMeasure =
      (Parisi.FiniteRecursion.environment m).toMeasure.map
        (Parisi.FiniteRecursion.oneDraw p q) :=
  rfl

public theorem MixtureExpand : Parisi.FiniteRecursion.MixtureExpandStatement := by
  intro hR hS p r n m q hOne s hs
  have hD : Measurable (Parisi.FiniteRecursion.draws (X := ℝ) n) := (hS hR).1 ℝ n
  rw [mixture_toMeasure, Measure.bind_apply hs hD.aemeasurable]
  exact lintegral_map (drawTest_measurable hs hD) hOne

end Parisi.FiniteRecursion.Proofs
