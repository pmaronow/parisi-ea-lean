module
public import Parisi.Bands.Statements.Maps

namespace Parisi.Bands.Proofs

open Parisi

private theorem entry_measurable {V : Type} [Countable V] (A : Window V)
    (hW : Continuous (window A)) :
    Measurable (fun σ : ℕ → Spin V => window A σ 0 1) := by
  have h01 : Continuous (fun R : Arr => R 0 1) :=
    (continuous_apply 1).comp (continuous_apply 0)
  exact (h01.comp hW).measurable

public theorem BandsSampleMaps : Parisi.BandsSampleMapsStatement := by
  intro hr V _ k A
  unfold Parisi.Contracts.ReplicasStatement at hr
  obtain ⟨hA, -, -, hD, -, -⟩ := hr
  refine ⟨(hA (Spin V)).1, fun i => ?_, ?_⟩
  · exact entry_measurable (A i) (hD V (A i)).1
  · exact measurable_pi_iff.mpr fun i => (hD V (A i)).2.1

end Parisi.Bands.Proofs
