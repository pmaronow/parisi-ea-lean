module
public import Parisi.Directing.Statements.Sampling

public section
open MeasureTheory Filter
namespace Parisi

theorem dirSampling_of_coordinates (hc : DirCoordinatesStatement) : DirSamplingStatement := by
  intro hr E _ _ _ _ _
  obtain ⟨hi, ha⟩ := hc.2.2 E
  have hk : Measurable (fun G : Law E => (replicas G).toMeasure) :=
    measurable_subtype_coe.comp (hr.1 E).1
  have hj : Measurable (fun v : ℕ → E => dirInner (v 0, v 1)) :=
    hi.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  exact ⟨((Measure.measurable_map _ hj).comp hk).subtype_mk,
    (Measure.measurable_map _ ha).comp hk⟩

theorem dirRealTest_of_pullProduct (hc : DirCoordinatesStatement)
    (hp : DirPullProductStatement) : DirRealTestStatement := by
  intro n f
  exact hp (ℕ → ℕ → ℝ) n f (fun j z => signed (z (2*j.val) (2*j.val+1)))
    (fun _ => hc.1.comp ((measurable_pi_apply _).comp (measurable_pi_apply _)))

theorem dirTestPullback_of_signed : DirTestPullbackStatement := by
  intro n f
  constructor
  · intro E _ _ v
    simp only [dirRealTest, dirArray, Nat.ne_of_lt (Nat.lt_succ_self _), ite_false,
      dirStream, dirSlot, dirInner]
  · intro R
    simp only [dirRealTest, dirForget, signed, Set.projIcc_val]

theorem dirMixed_of_bind (hc : DirCoordinatesStatement) (hs : DirSamplingStatement)
    (ht : DirRealTestStatement) (he : DirTestPullbackStatement) (hb : DirBindStatement) :
    DirMixedStatement := by
  intro hr E _ _ _ _ _ P D hd n f
  have ha := (hc.2.2 E).2
  have hk := (hs hr E).2
  have hm := (ht n f).1
  have heq : D.toMeasure.bind dirKernel = P.toMeasure.map dirForget := hd.2
  have hi : Integrable (dirRealTest f) (D.toMeasure.bind dirKernel) := by
    rw [heq]
    exact (ht n f).2 _
  have hmix := hb _ _ D.toMeasure dirKernel hk (dirRealTest f) hi
  calc
    _ = ∫ G, ∫ z, dirRealTest f z ∂dirKernel G ∂D.toMeasure := by
      apply integral_congr_ae
      refine Eventually.of_forall fun G => ?_
      refine Eq.trans ?_ (integral_map (μ := (replicas G).toMeasure)
        ha.aemeasurable hm.aestronglyMeasurable).symm
      exact integral_congr_ae (Eventually.of_forall fun v => ((he n f).1 E v).symm)
    _ = ∫ z, dirRealTest f z ∂D.toMeasure.bind dirKernel := hmix.2.symm
    _ = ∫ z, dirRealTest f z ∂P.toMeasure.map dirForget := by rw [heq]
    _ = _ := by
      rw [integral_map hc.2.1.aemeasurable hm.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall (he n f).2)

end Parisi
