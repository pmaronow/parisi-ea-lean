module
public import Parisi.Retention.Statements.Measurable

namespace Parisi.Retention.Proofs

open MeasureTheory

private lemma infinitePi_law_measurable (V : Type) [Fintype V] :
    Measurable (fun G : Law (Spin V) =>
      Measure.infinitePi (fun _ : ℕ => G.toMeasure)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Spin V))))) ?_
  rintro S ⟨s, t, ht, rfl⟩
  have htm : ∀ i ∈ s, MeasurableSet (t i) := fun i _ => ht i (Set.mem_univ i)
  have hfun : (fun G : Law (Spin V) =>
      Measure.infinitePi (fun _ : ℕ => G.toMeasure) ((s : Set ℕ).pi t)) =
      fun G : Law (Spin V) => ∏ i ∈ s, G.toMeasure (t i) := by
    funext G
    exact Measure.infinitePi_pi (fun _ : ℕ => G.toMeasure) htm
  show Measurable (fun G : Law (Spin V) =>
    Measure.infinitePi (fun _ : ℕ => G.toMeasure) ((s : Set ℕ).pi t))
  rw [hfun]
  exact Finset.measurable_fun_prod s fun i hi =>
    (Measure.measurable_coe (htm i hi)).comp measurable_subtype_coe

public theorem retentionReplicas : Parisi.retentionReplicasStatement := by
  intro V _
  unfold replicas
  exact Measurable.subtype_mk (infinitePi_law_measurable V)

end Parisi.Retention.Proofs
