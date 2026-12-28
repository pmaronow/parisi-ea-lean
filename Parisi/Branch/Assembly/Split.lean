module
public import Parisi.Branch.Statements.Split
public import Mathlib.MeasureTheory.Measure.Prod

public section
namespace Parisi
open MeasureTheory Local Branch

theorem branchLayout_of_edge (e : BranchEdgeStatement)
    (i : BranchIndexStatement) : BranchLayoutStatement :=
  fun V j => i V j (e V j)

theorem branchSplit_of_layout (l : BranchLayoutStatement)
    (r : BranchReindexStatement) (b : BranchBlocksStatement)
    (s : BranchScaleStatement) : BranchSplitStatement := by
  intro n x
  let I := Features (Outside x.i)
  let J := Outside x.i
  have h := (b I (J ⊕ Unit)).comp (r _ _ (index x.i) (l _ x.i))
  have k := ((MeasurePreserving.id (iid J).toMeasure).prod (s x.d.p)).comp (b J Unit)
  exact ((MeasurePreserving.id (iid I).toMeasure).prod k).comp h

theorem branchEnergy_of_layout (l : BranchLayoutStatement)
    (w : BranchWeightsOnEdgeStatement) (s : BranchEnergySumStatement)
    (b : BranchExtensionStatement) : BranchEnergyStatement := by
  intro n x z τ c
  obtain ⟨u, v, f⟩ := w _ x.D.K x.i x.D.valid
  obtain ⟨hd, hi⟩ := (b _ x.i).2 τ c
  rw [s n x (l _ x.i) u v f z, hd, hi]

end Parisi
