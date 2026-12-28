module
public import Parisi.CascadeClassification.Statements.Events

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory Set
open scoped ENNReal

private lemma pair_measurable (h : BlockMapsStatement) (n j : ℕ) :
    Measurable (blockPair n j) :=
  ((h n).2 j).2.measurable

private lemma left_finite (P : Law Arr) (n : ℕ) : IsFiniteMeasure (ggLeft P n) := by
  unfold ggLeft
  exact Measure.smul_finite _ (ENNReal.natCast_ne_top n)

private lemma right_finite (P : Law Arr) (n : ℕ) : IsFiniteMeasure (ggRight P n) := by
  unfold ggRight
  infer_instance

private lemma left_formula (h : BlockMapsStatement) (P : Law Arr) (n : ℕ)
    (A : Set (Block 1 n)) (hA : MeasurableSet A) (B : Set Signed) (hB : MeasurableSet B) :
    (ggLeft P n).real (A ×ˢ B) = n * jointMass P n A B n := by
  have hmap : (P.toMeasure.map (blockPair n n)) (A ×ˢ B)
      = P.toMeasure (block n ⁻¹' A ∩ hit B n) := by
    rw [Measure.map_apply (pair_measurable h n n) (hA.prod hB)]
    rfl
  rw [Measure.real, ggLeft, Measure.smul_apply, hmap, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  rfl

private lemma right_formula (h : BlockMapsStatement) (P : Law Arr) (n : ℕ)
    (A : Set (Block 1 n)) (hA : MeasurableSet A) (B : Set Signed) (hB : MeasurableSet B) :
    (ggRight P n).real (A ×ˢ B) =
      P.toMeasure.real (block n ⁻¹' A) * P.toMeasure.real (hit B 1) +
        ∑ j ∈ Finset.Ico 1 n, jointMass P n A B j := by
  have hblock : Measurable (block (C := 1) n) := (h n).1.measurable
  have hR1 : Measurable (fun R : Arr => R 0 1) := ((h n).2 1).1.measurable
  have hENN : (ggRight P n) (A ×ˢ B) =
      P.toMeasure (block n ⁻¹' A) * P.toMeasure (hit B 1) +
        ∑ j ∈ Finset.Ico 1 n, P.toMeasure (block n ⁻¹' A ∩ hit B j) := by
    unfold ggRight
    rw [Measure.add_apply, Measure.finsetSum_apply, Measure.prod_prod,
      Measure.map_apply hblock hA, Measure.map_apply hR1 hB]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply (pair_measurable h n j) (hA.prod hB)]
    rfl
  rw [Measure.real, hENN,
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
  rfl

public theorem RectangleFormula : Parisi.CascadeClassification.RectangleFormulaStatement := by
  intro h P n _hn
  refine ⟨left_finite P n, right_finite P n, ?_⟩
  intro A hA B hB
  exact ⟨left_formula h P n A hA B hB, right_formula h P n A hA B hB⟩

end Parisi.CascadeClassification.Proofs
