module
public import Parisi.Retention.Statements.Measurable

namespace Parisi.Retention.Proofs

open MeasureTheory

variable {V : Type}

private lemma sym2_entry_measurable (s : Sym2 V) :
    Measurable (fun K : Profile V =>
      Sym2.lift ⟨fun i j => (K i j + K j i) / 2, fun _ _ => by simp only [add_comm]⟩ s) := by
  induction s using Sym2.ind with
  | h i j =>
    simp only [Sym2.lift_mk]
    have h1 : Measurable (fun K : Profile V => K i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have h2 : Measurable (fun K : Profile V => K j i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply j)
    exact (h1.add h2).div_const 2

private lemma edgeEntry_measurable (e : Edge V) :
    Measurable (fun K : Profile V => edgeEntry K e) := by
  obtain ⟨s, hs⟩ := e
  exact sym2_entry_measurable s

private lemma amplitudes_measurable (p : Parameters) (f : Features V) :
    Measurable (fun K : Profile V => amplitudes p K f) := by
  rcases f with v | e
  · exact measurable_const
  · exact ((edgeEntry_measurable e).const_mul p.t).sqrt

public theorem retentionEnergy : Parisi.retentionEnergyStatement := by
  intro p V _ _
  refine Measurable.of_eval fun σ => ?_
  unfold profileEnergy amplitudeEnergy
  refine Finset.measurable_fun_sum _ fun f _ => ?_
  exact (((amplitudes_measurable p f).comp measurable_fst).mul
    ((measurable_pi_apply f).comp measurable_snd)).mul_const _

end Parisi.Retention.Proofs
