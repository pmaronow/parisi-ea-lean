module
public import Parisi.GibbsSpecification.Statements.Lift

public section
open MeasureTheory Filter Topology TopologicalSpace
namespace Parisi
open Contracts

theorem gsAbove_of_extract (hw : WeakLawsStatement) (hm : GSJointMapsStatement)
    (ha : GSAdmissibleStatement) (hp : GSProjectedLawStatement)
    (hs : GSSelectStatement) (he : GSExtractStatement) : GSAboveStatement := by
  intro p d P
  have : BorelSpace (Law (Spin (Lattice d))) := (hw.1 (Spin (Lattice d))).1
  have : PolishSpace (Law (Spin (Lattice d))) := SpinGlass.state_polish d.val
  have : BorelSpace (Joint d) := by unfold Joint; infer_instance
  obtain ⟨j, hj, hjP⟩ := hs hp p d P
  obtain ⟨k, Q, hk, hQ⟩ := he ha p d j hj
  refine ⟨Q, ⟨gsKs d, (ha d).2.2, j ∘ k, hQ⟩, ?_⟩
  apply Subtype.ext
  change (Q.map (gsProject p d)).toMeasure = P.val.toMeasure
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := hQ.2 (f.compContinuous ⟨gsProject p d, (hm p d).1⟩)
  have eq (ν : SpinGlass.JointLaw d.val) :
      (∫ z, f z ∂(ν.map (gsProject p d)).toMeasure) =
      ∫ z, f (gsProject p d z) ∂ν.toMeasure :=
    integral_map (hm p d).2.1.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [eq Q]
  exact tendsto_nhds_unique hf
    (((hjP f).comp hk.tendsto_atTop).congr' (Eventually.of_forall fun m =>
      eq (gsPhysicalLaw p d (j (k m)))))

theorem gsRecover_of_sparse (hc : GSCoordinatesStatement) (hg : GSGaussianStatement) :
    GSRecoverStatement := by
  intro p d Q h
  have hz : ∀ᵐ w ∂Q.toMeasure.map Prod.fst, gsSparse (gsLatticeStep d) w := by
    rw [SpinGlass.periodicLimit_disorder_marginal h]
    exact hg.2 p d _ _
  have heq : gsInsert p d ∘ gsProject p d =ᵐ[Q.toMeasure] id :=
    (ae_of_ae_map measurable_fst.aemeasurable hz).mono fun z hzw =>
      Prod.ext ((hc.2.2.1 p d _ _ (hc.1 d).1).2 z.1 hzw) rfl
  obtain ⟨_, hm, hi⟩ := hc.2.2.2.2 p d
  apply Subtype.ext
  exact (Measure.map_map hi hm).trans ((Measure.map_congr heq).trans Measure.map_id)

theorem gsLift_of_above (hu : GSAboveStatement) (hr : GSRecoverStatement) :
    GSLiftStatement := by
  intro p d P
  obtain ⟨Q, hQ, hP⟩ := hu p d P
  rw [← hP, hr p d Q hQ]
  exact hQ

theorem gsLift_of_extract (hw : WeakLawsStatement) (hc : GSCoordinatesStatement)
    (hr : GSRangeStatement) (hp : GSProjectionStatement)
    (hs : GSSelectStatement) (he : GSExtractStatement) : GSLiftStatement :=
  gsLift_of_above (gsAbove_of_extract hw hc.2.2.2.2 hr.1 hp.2 hs he)
    (gsRecover_of_sparse hc hp.1)

end Parisi
