module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

open MeasureTheory Parisi Parisi.Local Parisi.Typical

private lemma enclose_shrink_eq {C : Radius} (R : Overlaps C.val)
    (hR : ∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1)
    (hshr : ∀ R : Overlaps C.val, (∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ i j, (shrink R i j).val = (R i j).val) :
    enclose C (shrink R) = R := by
  funext i j
  apply Subtype.ext
  have h1 : (shrink R i j).val = (R i j).val := hshr R hR i j
  show (clip C (shrink R i j).val).val = (R i j).val
  rw [h1, clip, Set.projIcc_of_mem]

public theorem TypicalReenclose : Parisi.TypicalReencloseStatement := by
  intro C P hP hcs hce _ hcl
  have hMs : Measurable (shrink (c := C.val)) := hcs.measurable
  have hMe : Measurable (enclose C) := hce.measurable
  have hP' : ∀ᵐ R ∂P.toMeasure, ∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1 := hP
  have hae : enclose C ∘ shrink =ᵐ[P.toMeasure] id := by
    filter_upwards [hP'] with R hR
    exact enclose_shrink_eq R hR hcl
  have hfin : (reduced P).map (enclose C) = P := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold reduced
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    show Measure.map (enclose C) (Measure.map shrink P.toMeasure) = P.toMeasure
    rw [Measure.map_map hMe hMs, Measure.map_congr hae, Measure.map_id]
  exact hfin.symm

end Parisi.Typical.Proofs
