module
public import Parisi.AuxPath.Statements.IPIndex

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial AuxPath.IP

theorem auxPathIPIndex_of_leaves
    (he : auxPathIPLevelsStatement) (hi : auxPathIPNodesStatement) (hs : auxPathIPSplitStatement)
    (hf : auxPathIPForestStatement) (hl : auxPathIPLabelsStatement)
    (hn : auxPathIPNormalizeStatement) (hw : auxPathIPWeightMeasStatement)
    (hp : auxPathIPWeightLawStatement) (hv : auxPathIPVertexStatement)
    (ha : auxPathIPEdgeStatement) (hm : auxPathIPMarksStatement) (hc : auxPathIPCoordStatement)
    (hj : auxPathIPNoiseJoinStatement) (ht : auxPathIPNoiseMatchStatement) :
    auxPathIPIndexStatement := by
  intro d L
  have h1 := hp hf hs hi hn hl hw (depth d) (ipExponent d) (he d)
  have h2 := hm hv (depth d) (Vec d L) (iid (Torus d L))
  have h3 := hc ha d L (h1.prod h2)
  obtain ⟨h4, h5⟩ := hj d L (he d)
  exact ⟨he d, h3, ht d L h3 h4 h5⟩

end Parisi
