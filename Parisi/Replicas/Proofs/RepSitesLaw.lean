module
public import Parisi.Replicas.Statements.Cylinders

namespace Parisi.Replicas.Proofs

open MeasureTheory

private lemma repSites_tuple_measurable {V : Type} (A : Finset V) (n : ℕ)
    (hA : Measurable (Parisi.repSites A)) :
    Measurable (fun σ : Fin n → Parisi.Spin V => fun i => Parisi.repSites A (σ i)) :=
  Measurable.of_eval (fun i => hA.comp (measurable_pi_apply i))

public theorem RepSitesLaw : Parisi.RepSitesLawStatement := by
  intro V A hA G n
  refine ⟨repSites_tuple_measurable A n hA, ?_⟩
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => G.toMeasure)
    (f := fun _ : Fin n => Parisi.repSites A) (fun _ => hA.aemeasurable)
  exact key

end Parisi.Replicas.Proofs
