module
public import Parisi.AuxLevel.Statements.Derivatives

@[expose] public section
namespace Parisi
open Spatial

theorem alRealSlot_of_derivatives (hc : ALCoordinateStatement) (hm : ALLogMeasStatement)
    (ha : ALPositionStatement) (hv : ALValueDiffStatement) (hg : ALGradDiffStatement)
    (hl : ALLogDiffStatement) (hf : ALFieldDiffStatement) (hd : ALProductDiffStatement)
    (hs : ALScoreBoundStatement) (hb : ALFieldBoundStatement) (hu : ALMultiplierBoundStatement) :
    ALRealSlotStatement := by
  intro he ht p d L hp hr j hj i σ x
  have hv' := hv p d L hp (ha d L)
  have hl' := hl p d L hp (ha d L) hv'
  have hf' := hf p d L (hg p d L hp (ha d L))
  obtain ⟨hF, hD⟩ := hb p d L hp hr j hj (i.val+1) σ x
  have hM := hu p d L j (i.val+1) σ x hF hD (hs p d L hp hr _ σ x)
  exact hc he ht _ (alIndex i x) _ _ _ (hm p d L hp σ) (hr.1 σ) hF hM
    (hd p d L hl' hf' j hj i σ x)

end Parisi
