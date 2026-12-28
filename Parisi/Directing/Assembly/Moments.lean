module
public import Parisi.Directing.Statements.Moments
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

public section
open MeasureTheory Filter
namespace Parisi

theorem dirNested_of_weak : DirNestedStatement := by
  intro hw
  refine ⟨(hw.1 Signed).1, ?_⟩
  intro h
  have hy := hw.1 (Law Signed)
  refine ⟨hy.1, ?_⟩
  intro Q Q' ht
  exact tendsto_nhds_unique tendsto_const_nhds ((hy.2 (fun _ => Q) Q').mp ht)

theorem dirDiag_of_eval (he : DirEvalStatement) : DirDiagStatement := by
  intro _ Q n j f
  have hm : Measurable (evalProduct j f) :=
    (he (Fin 1 → Law Signed) n f (fun i M => M (j i))
      (fun i => measurable_pi_apply (j i))).1
  have hc : Measurable (fun q : Law Signed => fun _ : Fin 1 => q) :=
    Measurable.of_eval (fun _ => measurable_id)
  exact integral_map hc.aemeasurable hm.aestronglyMeasurable

theorem dirTestMoments_of_diag (hd : DirDiagStatement) : DirTestMomentsStatement := by
  intro _ P Q Q' h h' n j f
  have heq : (∫ q, dirMoment f q ∂Q.toMeasure) = ∫ q, dirMoment f q ∂Q'.toMeasure :=
    (h n f).trans (h' n f).symm
  rw [hd Q' n j f, ← heq, ← hd Q n j f]
  exact tendsto_const_nhds

theorem dirUnique_of_testMoments (ht : DirTestMomentsStatement) (hp : DirProjectStatement)
    (hn : DirNestedStatement) : DirUniqueStatement := by
  intro hw P Q Q' h h'
  let := (hn hw).1
  have htup := (hw.2.2.1 1 _ _).mpr (ht P Q Q' h h')
  exact (hn hw).2.2 Q Q' (hp Q Q' htup)

end Parisi
