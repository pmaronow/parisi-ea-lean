module
public import Parisi.HilbertRepresentation.Statements.Sampling

namespace Parisi.HilbertRepresentation.Proofs

open MeasureTheory OverlapPaper

private theorem hrBall_measurableSet : MeasurableSet {v : Parisi.Hilbert | ‖v‖ ≤ 1} := by
  have : BorelSpace Parisi.Hilbert := ⟨rfl⟩
  exact measurableSet_le measurable_norm measurable_const

private theorem hrSupport_ae_ball_of_lift (hI : Measurable Parisi.hrInclude)
    (g : Parisi.Law DSNormBall) :
    ∀ᵐ v ∂(Parisi.hrLift g).toMeasure, ‖v‖ ≤ 1 := by
  change ∀ᵐ v ∂(g.toMeasure.map Parisi.hrInclude), ‖v‖ ≤ 1
  refine (MeasureTheory.ae_map_iff (p := fun v : Parisi.Hilbert => ‖v‖ ≤ 1)
    hI.aemeasurable hrBall_measurableSet).2 ?_
  exact ae_of_all _ (fun x => x.2)

private theorem hrSupport_measurableSet :
    MeasurableSet {G : Parisi.Law Parisi.Hilbert | ∀ᵐ v ∂G.toMeasure, ‖v‖ ≤ 1} := by
  have hf : Measurable fun G : Parisi.Law Parisi.Hilbert =>
      G.toMeasure {v : Parisi.Hilbert | ‖v‖ ≤ 1} :=
    (Measure.measurable_coe hrBall_measurableSet).comp measurable_subtype_coe
  have hset : {G : Parisi.Law Parisi.Hilbert | ∀ᵐ v ∂G.toMeasure, ‖v‖ ≤ 1} =
      (fun G : Parisi.Law Parisi.Hilbert => G.toMeasure {v : Parisi.Hilbert | ‖v‖ ≤ 1}) ⁻¹' {1} := by
    ext G
    exact mem_ae_iff_prob_eq_one hrBall_measurableSet
  rw [hset]
  exact hf (measurableSet_singleton 1)

public theorem HrSupport : Parisi.HrSupportStatement := by
  unfold Parisi.HrSupportStatement
  intro hI hL Λ
  have key : ∀ᵐ G ∂(Λ.toMeasure.map Parisi.hrLift), ∀ᵐ v ∂G.toMeasure, ‖v‖ ≤ 1 :=
    (MeasureTheory.ae_map_iff
      (p := fun G : Parisi.Law Parisi.Hilbert => ∀ᵐ v ∂G.toMeasure, ‖v‖ ≤ 1)
      hL.aemeasurable hrSupport_measurableSet).2
      (ae_of_all _ (fun g => hrSupport_ae_ball_of_lift hI g))
  exact key

end Parisi.HilbertRepresentation.Proofs
