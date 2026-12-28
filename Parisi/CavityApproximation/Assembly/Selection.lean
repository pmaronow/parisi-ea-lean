module
public import Parisi.CavityApproximation.Statements.Selection

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caRealize_of_normal (nr : NormalRealizationStatement) : caRealizeStatement := by
  intro p C n m R B rows
  exact ((nr (Fin n)).2 (Fin m) (caCov p n R) B rows).2

theorem caFactors_of_normal (nr : NormalRealizationStatement) (cov : caCovarianceStatement)
    (choose : caChooseFactorStatement) : caFactorsStatement :=
  choose nr cov

theorem caSelection_of_rows (ker : caKernelFactsStatement) (realize : caRealizeStatement)
    (fac : caFactorsStatement) (pick : caFixedPickStatement) (push : caPushBindStatement) :
    caSelectionStatement := by
  intro p C P hP m n r e he
  exact push _ _ _ P (caKernel p m) (caKernel p n) (caPick r) (caRotate e)
    (ker p C m).2.2.1 (ker p C n).2.2.1
    (.of_eval fun i => measurable_pi_apply (r i))
    (.of_eval fun i => .of_eval fun j =>
      (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i)))
    (congrArg ProbabilityMeasure.toMeasure (hP.2 e))
    (hP.1.mono fun R hR => pick realize fac p C m n r e he R hR)

theorem caNegation_of_rows (ker : caKernelFactsStatement) (realize : caRealizeStatement)
    (fac : caFactorsStatement) (neg : caFixedNegStatement) (push : caPushBindStatement) :
    caNegationStatement := by
  intro p C P hP n
  exact push _ _ _ P (caKernel p n) (caKernel p n) (fun y => -y) id
    (ker p C n).2.2.1 (ker p C n).2.2.1 measurable_id.neg measurable_id
    Measure.map_id (hP.1.mono fun R hR => neg realize fac p C n R hR)

theorem caPrefix_of_selection (sel : caSelectionStatement) : caPrefixStatement := by
  intro p C P hP m n hnm
  exact sel p C P hP m n (Fin.castLE hnm) (Equiv.refl ℕ) (fun _ => rfl)

theorem caPairs_of_selection (sel : caSelectionStatement) (perm : caPairPermStatement) :
    caPairsStatement := by
  intro p C P hP m i j hij
  obtain ⟨e, he⟩ := perm m i j hij
  exact sel p C P hP m 2 (caPair i j) e he

end Parisi
