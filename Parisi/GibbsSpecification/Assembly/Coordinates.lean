module
public import Parisi.GibbsSpecification.Statements.Coordinates

public section
namespace Parisi

theorem gsDirections_of_units (hu : GSUnitsStatement) (hp : GSPairStatement) :
    GSDirectionsStatement :=
  fun d => ⟨hp d _ _ (hu d).1, fun n hn => hp d _ _ ((hu d).2 n hn)⟩

theorem gsJointMaps_of_maps (hd : GSDirectionsStatement) (hm : GSMapsStatement) :
    GSJointMapsStatement := by
  intro p d
  obtain ⟨h, r, w⟩ := hm p d _ _ (hd d).1
  exact ⟨(h.comp continuous_fst).prodMk continuous_snd,
    (r.comp measurable_fst).prodMk measurable_snd, (w.comp measurable_fst).prodMk measurable_snd⟩

theorem gsCoordinates_of_units
    (hu : GSUnitsStatement) (hp : GSPairStatement) (hd : GSDisplacementStatement)
    (hc : GSCodecStatement) (hm : GSMapsStatement) : GSCoordinatesStatement :=
  let hs := gsDirections_of_units hu hp
  ⟨hs, hd, hc, hm, gsJointMaps_of_maps hs hm⟩

end Parisi
