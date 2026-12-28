module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.Cascade

variable {d : Dim} {L : Side}

private lemma measurable_leafField_ppn (α : Leaves d) :
    Measurable fun τ : Tree d L => leafField τ α := by
  refine Measurable.of_eval fun x => ?_
  unfold leafField pathAt pathMarks
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  by_cases h : i.val < depth d
  · simp only [h, ite_true]
    exact (measurable_pi_apply x).comp
      ((measurable_pi_apply (child α i)).comp ((measurable_pi_apply i).comp measurable_snd))
  · simp only [h, ite_false]
    exact measurable_const

private lemma measurable_exp_twist_leaf_ppn (a : Vec d L) (σ : Spin (Torus d L)) (α : Leaves d) :
    Measurable fun τ : Tree d L => Real.exp (twist a (leafField τ α) σ) := by
  unfold twist
  refine Real.measurable_exp.comp (Finset.measurable_sum _ fun x _ => ?_)
  exact (((measurable_pi_apply x).comp (measurable_leafField_ppn α)).const_mul (a x)).mul_const _

public theorem PPNLeafEval : Parisi.PPNLeafEvalStatement := by
  intro d L a σ α
  exact measurable_exp_twist_leaf_ppn a σ α

end Parisi.PinProducts.Proofs
