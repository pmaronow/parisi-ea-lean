module
public import Parisi.WeakLaws.Statements.Moments
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
open MeasureTheory
namespace Parisi

theorem wlMomentContinuous : wlMomentContinuousStatement := by
  intro k n j f
  unfold evalProduct
  exact continuous_finsetProd _ fun i _ =>
    (ProbabilityMeasure.continuous_integral_continuousMap (f i)).comp (continuous_apply (j i))

theorem wlMomentFamily_of_mul_separate (hm : wlMomentMulStatement)
    (hs : wlMomentSeparateStatement) : wlMomentFamilyStatement := by
  intro k
  refine ⟨⟨0, Fin.elim0, Fin.elim0, ?_⟩, hm k, hs k⟩
  intro M
  simp [evalProduct]

theorem wlMomentTests_of_continuous (hc : wlMomentContinuousStatement) :
    wlMomentTestsStatement := by
  intro k P Q
  constructor
  · intro h n j f
    exact h ⟨_, hc k n j f⟩ ⟨n, j, f, fun _ => rfl⟩
  · rintro h g ⟨n, j, f, hg⟩
    unfold wlTest
    simp only [hg]
    exact h n j f

theorem wlMoments_of_compact_density_family_tests (hw : wlCompactStatement)
    (hd : wlDensityStatement) (hf : wlMomentFamilyStatement)
    (ht : wlMomentTestsStatement) : wlMomentsStatement := by
  intro k P Q
  let : BorelSpace (Law Signed) := (hw Signed).1
  exact (hd _ P Q _ (hf k)).trans (ht k P Q)

theorem wlMoments_of_parts (hw : wlCompactStatement) (hd : wlDensityStatement)
    (hm : wlMomentMulStatement) (hs : wlMomentSeparateStatement) : wlMomentsStatement :=
  wlMoments_of_compact_density_family_tests hw hd (wlMomentFamily_of_mul_separate hm hs)
    (wlMomentTests_of_continuous wlMomentContinuous)

end Parisi
