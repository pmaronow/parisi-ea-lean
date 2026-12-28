module
public import Parisi.Replicas.Statements.Sampling

namespace Parisi.Replicas.Proofs

open MeasureTheory

variable {X : Type} [MeasurableSpace X]

private lemma measurable_infinitePi_box (s : Finset ℕ) (t : ℕ → Set X)
    (mt : ∀ i, MeasurableSet (t i)) :
    Measurable (fun G : Law X =>
      Measure.infinitePi (fun _ : ℕ => G.toMeasure) (Set.pi (s : Set ℕ) t)) := by
  have h : ∀ G : Law X, Measure.infinitePi (fun _ : ℕ => G.toMeasure) (Set.pi (s : Set ℕ) t)
      = ∏ i ∈ s, G.toMeasure (t i) := fun G =>
    Measure.infinitePi_pi (μ := fun _ : ℕ => G.toMeasure) (fun i _ => mt i)
  simp only [h]
  exact Finset.measurable_prod s
    (fun i _ => (Measure.measurable_coe (mt i)).comp measurable_subtype_coe)

private lemma measurable_infinitePi_law :
    Measurable (fun G : Law X => Measure.infinitePi (fun _ : ℕ => G.toMeasure)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  exact measurable_infinitePi_box s t (fun i => ht i (Set.mem_univ i))

private lemma measurable_replicas_law :
    Measurable (fun G : Law X =>
      (Measure.infinitePi (fun _ : ℕ => G.toMeasure)).toProbabilityMeasure) :=
  measurable_infinitePi_law.subtype_mk

public theorem RepKernel : Parisi.RepKernelStatement := by
  unfold Parisi.RepKernelStatement
  intro X _
  exact measurable_replicas_law

end Parisi.Replicas.Proofs
