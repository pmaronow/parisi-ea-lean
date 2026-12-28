module
public import Parisi.FiniteRecursion.Statements.Experiment

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Parisi.Cascade Parisi.FiniteRecursion

private lemma measurable_marks_child {r : ℕ} (i : Fin r) :
    Measurable (fun w : Marks r ℝ × Branches r => w.1 i (child w.2 i)) := by
  refine measurable_from_prod_countable_left (fun y => ?_)
  show Measurable fun x : Marks r ℝ => x i (child y i)
  exact (measurable_pi_apply (child y i)).comp (measurable_pi_apply i)

private lemma measurable_linear_pathMarks {r : ℕ} (d : Fin r → ℝ) :
    Measurable (fun w : Marks r ℝ × Branches r => linear d (pathMarks w.2 w.1)) := by
  unfold linear
  refine Finset.measurable_fun_sum _ (fun i _ => ?_)
  exact measurable_const.mul (measurable_marks_child i)

private lemma measurable_readout_uncurry (p : Parisi.Parameters) (r : ℕ) (q : Grid r) :
    Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      readout p q v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  have hw : Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      ((v.2.1, v.2.2.1) : Marks r ℝ × Branches r)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hlin : Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      linear (gaps p q) (pathMarks v.2.2.1 v.2.1)) :=
    (measurable_linear_pathMarks (gaps p q)).comp hw
  have hx : Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      Real.sqrt (rootVar p q) * v.1) :=
    measurable_const.mul measurable_fst
  have he : Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      Real.sqrt (lastVar p q) * v.2.2.2) :=
    measurable_const.mul (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (hx.add hlin).add he

private lemma measurable_observation_uncurry (p : Parisi.Parameters) (r n : ℕ) (q : Grid r) :
    Measurable (fun v : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ) =>
      observation p q v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  refine measurable_pi_iff.2 (fun j => ?_)
  have hj : Measurable (fun v : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ) =>
      ((v.1, v.2.1, v.2.2.1 j, v.2.2.2 j) : ℝ × Marks r ℝ × Branches r × ℝ)) := by
    fun_prop
  exact (measurable_readout_uncurry p r q).comp hj

public theorem ObservationMeasurable : Parisi.FiniteRecursion.ObservationMeasurableStatement := by
  unfold Parisi.FiniteRecursion.ObservationMeasurableStatement
  intro p r q
  exact ⟨measurable_readout_uncurry p r q, fun n => measurable_observation_uncurry p r n q⟩

end Parisi.FiniteRecursion.Proofs
