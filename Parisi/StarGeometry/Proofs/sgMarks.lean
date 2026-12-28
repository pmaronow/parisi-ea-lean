module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.Cascade

variable {d : Dim} {L : Side}

private lemma leafField_apply_eq (τ : Tree d L) (α : Leaves d) (x : Torus d L) :
    leafField τ α x = Real.sqrt (delta d) * ∑ i : Fin (depth d), τ.2 i (child α i) x := by
  simp [leafField, pathAt, pathMarks, Fin.is_lt]

private lemma leafField_coord_measurable (α : Leaves d) (x : Torus d L) :
    Measurable (fun τ : Tree d L => leafField τ α x) := by
  simp only [leafField_apply_eq]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (measurable_pi_apply x).comp
    ((measurable_pi_apply (child α i)).comp ((measurable_pi_apply i).comp measurable_snd))

private lemma twist_leafField_measurable (a : Vec d L) (s : Spin (Torus d L)) (α : Leaves d) :
    Measurable (fun τ : Tree d L => twist a (leafField τ α) s) := by
  unfold twist
  refine Finset.measurable_sum _ (fun x _ => ?_)
  exact ((leafField_coord_measurable α x).const_mul (a x)).mul_const (sign (s x))

public theorem sgMarks : Parisi.sgMarksStatement := by
  unfold Parisi.sgMarksStatement
  intro d L a s
  refine measurable_from_prod_countable_left (fun α => ?_)
  show Measurable fun τ : Tree d L => Real.exp (twist a (leafField τ α) s)
  exact Real.continuous_exp.measurable.comp (twist_leafField_measurable a s α)

end Parisi.StarGeometry.Proofs
