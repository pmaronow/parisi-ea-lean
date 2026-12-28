module
public import Parisi.CascadeClassification.Statements.Selection

open MeasureTheory Set

namespace Parisi.CascadeClassification.Proofs

private theorem pair_eq_embed_clip01 (R : Arr) (h : 0 ≤ (R 0 1).val) :
    R 0 1 = embed (clip01 R) := by
  apply Subtype.ext
  have hx : (R 0 1).val ∈ Icc (0 : ℝ) 1 := ⟨h, (R 0 1).property.2⟩
  show (R 0 1).val = (projIcc (0 : ℝ) 1 zero_le_one (R 0 1).val : ℝ)
  rw [Set.projIcc_of_mem zero_le_one hx]

public theorem Reinclude : Parisi.CascadeClassification.ReincludeStatement := by
  intro hclip hemb P hP
  have hm1 : Measurable clip01 := hclip.measurable
  have hm2 : Measurable embed := hemb.measurable
  have hae : (fun R : Arr => R 0 1) =ᵐ[P.toMeasure] (fun R : Arr => embed (clip01 R)) := by
    filter_upwards [hP] with R hR
    exact pair_eq_embed_clip01 R hR
  apply Subtype.ext
  show P.toMeasure.map (fun R : Arr => R 0 1) = (P.toMeasure.map clip01).map embed
  rw [Measure.map_map hm2 hm1]
  exact Measure.map_congr hae

end Parisi.CascadeClassification.Proofs
