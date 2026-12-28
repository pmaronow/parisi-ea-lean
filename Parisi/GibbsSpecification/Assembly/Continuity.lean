module
public import Parisi.GibbsSpecification.Statements.Continuity

public section
open MeasureTheory Set
namespace Parisi
open Main

theorem gsContinuous_of_atoms
    (hc : GSCylinderStatement) (hm : GSClopenMassStatement)
    (he : GSEnergyContinuousStatement) (hw : GSWeightsStatement)
    (hp : GSPatchStatement) (hi : GSAtomIntegralStatement) : GSContinuousStatement := by
  intro p d A B s t
  have hD := hc d B t
  have hleft := (hm d _ ((hc d A s).inter hD)).comp
    (continuous_snd (X := Disorder d (Lattice d)))
  have hright : Continuous (fun z : Joint d =>
      ∫ σ in cylinder B t, specification p z.1 A σ s ∂z.2.toMeasure) := by
    have hsum (z : Joint d) := hi hc d (gsPatch A) (fun σ => specification p z.1 A σ s)
      (hp p d A s z.1) z.2 (cylinder B t) hD.isOpen.measurableSet
    simp_rw [hsum]
    refine continuous_finsetSum _ fun b _ => ?_
    exact ((hw he p d A s).1.comp (continuous_fst.prodMk continuous_const)).mul
      ((hm d _ (hD.inter (hc d (gsPatch A) b))).comp continuous_snd)
  exact hleft.sub hright

theorem gsAnalytic_of_continuity
    (hc : GSCylinderStatement) (hm : GSClopenMassStatement)
    (he : GSEnergyContinuousStatement) (hw : GSWeightsStatement)
    (hp : GSPatchStatement) (hi : GSAtomIntegralStatement)
    (hb : GSRegularBoundStatement) : GSAnalyticStatement :=
  ⟨hc, gsContinuous_of_atoms hc hm he hw hp hi, hb he hw⟩

end Parisi
