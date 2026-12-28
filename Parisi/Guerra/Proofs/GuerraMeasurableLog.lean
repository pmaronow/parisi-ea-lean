module
public import Parisi.Guerra.Statements.Pressure

namespace Parisi.Guerra.Proofs

open MeasureTheory Parisi

private lemma edge_term_measurable {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (σ : Spin V) (e : Edge V) :
    Measurable fun x : GuerraSamples V =>
      Real.sqrt (p.t / Fintype.card V) * x.2 e * edgeSign σ e := by
  exact ((measurable_pi_apply e).comp measurable_snd).const_mul _ |>.mul_const _

private lemma field_term_measurable {V : Type} [Fintype V] [DecidableEq V]
    (σ : Spin V) (i : V) :
    Measurable fun x : GuerraSamples V => x.1 i * sign (σ i) := by
  exact ((measurable_pi_apply i).comp measurable_fst).mul_const _

private lemma fixed_energy_measurable {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (σ : Spin V) :
    Measurable fun x : GuerraSamples V => guerraEnergy p x σ := by
  unfold guerraEnergy
  refine Measurable.add ?_ ?_
  · exact Finset.measurable_sum _ fun e _ => edge_term_measurable p σ e
  · exact Finset.measurable_sum _ fun i _ => field_term_measurable σ i

private lemma partition_measurable {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) :
    Measurable fun x : GuerraSamples V => partition (guerraEnergy p x) := by
  unfold partition
  exact Finset.measurable_sum _ fun σ _ => (fixed_energy_measurable p σ).exp

public theorem GuerraMeasurableLog : Parisi.GuerraMeasurableLogStatement := by
  intro p V _ _
  unfold guerraLogZ
  exact (partition_measurable p).log

end Parisi.Guerra.Proofs
