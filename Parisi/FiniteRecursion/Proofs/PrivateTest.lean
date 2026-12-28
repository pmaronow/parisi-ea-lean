module
public import Parisi.FiniteRecursion.Statements.Blocks

set_option maxHeartbeats 400000

open MeasureTheory
open Parisi.Cascade Parisi.FiniteRecursion

namespace Parisi.FiniteRecursion.Proofs

private lemma privateTest_measurable_aux (p : Parameters) (r n : ℕ)
    (q : Grid r) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s)
    (hG : Measurable (fun v : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ) =>
      observation p q v.1 v.2.1 v.2.2.1 v.2.2.2)) :
    Measurable (fun u : ℝ × Marks r ℝ × Labels r n => privateTest p q s u.1 u.2.1 u.2.2) := by
  have hK : Measurable (fun w : (ℝ × Marks r ℝ × Labels r n) × (Fin n → ℝ) =>
      ((w.1.1, w.1.2.1, w.1.2.2, w.2) : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ))) := by
    fun_prop
  have hSm := hK (hG hs)
  exact measurable_measure_prodMk_left (ν := (Parisi.iid (Fin n)).toMeasure) hSm

private lemma frozen_eq_privateTest_aux (p : Parameters) (r n : ℕ)
    (q : Grid r) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s)
    (a : Labels r n)
    (hF : Measurable (fun v : ℝ × Marks r ℝ × (Fin n → ℝ) =>
      observation p q v.1 v.2.1 a v.2.2)) :
    frozen p q a s =
      ∫⁻ x, ∫⁻ z, privateTest p q s x z a
        ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure := by
  have hG : (gaussianInputs r n).toMeasure =
      normal.toMeasure.prod
        ((markLaw (normals r)).toMeasure.prod (Parisi.iid (Fin n)).toMeasure) := rfl
  unfold frozen
  rw [Measure.map_apply hF hs, hG, Measure.prod_apply (hF hs)]
  refine lintegral_congr (fun x => ?_)
  rw [Measure.prod_apply (measurable_prodMk_left (x := x) (hF hs))]
  rfl

public theorem PrivateTest : Parisi.FiniteRecursion.PrivateTestStatement := by
  unfold Parisi.FiniteRecursion.PrivateTestStatement
  intro hObs p r n q s hs
  have hG : Measurable (fun v : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ) =>
      observation p q v.1 v.2.1 v.2.2.1 v.2.2.2) :=
    (hObs p r q).2 n
  refine ⟨privateTest_measurable_aux p r n q s hs hG, fun a => ?_⟩
  have hK : Measurable (fun v : ℝ × Marks r ℝ × (Fin n → ℝ) =>
      ((v.1, v.2.1, a, v.2.2) : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ))) := by
    fun_prop
  have hF : Measurable (fun v : ℝ × Marks r ℝ × (Fin n → ℝ) =>
      observation p q v.1 v.2.1 a v.2.2) := hG.comp hK
  exact frozen_eq_privateTest_aux p r n q s hs a hF

end Parisi.FiniteRecursion.Proofs
