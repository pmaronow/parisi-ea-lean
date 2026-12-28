module
public import Parisi.Permutations.Statements.Gibbs

namespace Parisi.Permutations.Proofs

open MeasureTheory

private lemma realized_toMeasure_apply {V : Type} [Fintype V] [DecidableEq V] (p : Parameters)
    (K : Profile V) (z : Noise V) {s : Set (Spin V)} (hs : MeasurableSet s) :
    ((profileKernel p K).realized z).toMeasure s =
      ∑ x, s.indicator (fun y => ENNReal.ofReal
        (Real.exp (profileEnergy p K z y) / ∑ w, Real.exp (profileEnergy p K z w))) x := by
  have h := PMF.toMeasure_ofFintype_apply (f := fun y => ENNReal.ofReal
    (Real.exp (profileEnergy p K z y) / ∑ w, Real.exp (profileEnergy p K z w)))
    (h := by
      have hpos : 0 < ∑ w, Real.exp (profileEnergy p K z w) :=
        Finset.sum_pos (fun w _ => Real.exp_pos _) Finset.univ_nonempty
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun x _ => (div_pos (Real.exp_pos _) hpos).le),
        ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]) s hs
  exact h.trans (tsum_fintype _)

private lemma measurable_energy {V : Type} [Fintype V] [DecidableEq V] (p : Parameters)
    (K : Profile V) (σ : Spin V) :
    Measurable (fun z : Noise V => profileEnergy p K z σ) := by
  unfold profileEnergy amplitudeEnergy
  fun_prop

private lemma measurable_indicator_weight {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (s : Set (Spin V)) (x : Spin V) :
    Measurable (fun z : Noise V => s.indicator (fun y => ENNReal.ofReal
      (Real.exp (profileEnergy p K z y) / ∑ w, Real.exp (profileEnergy p K z w))) x) := by
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    have hS : Measurable (fun z : Noise V => ∑ w, Real.exp (profileEnergy p K z w)) :=
      Finset.measurable_fun_sum _ fun w _ => Real.measurable_exp.comp (measurable_energy p K w)
    exact ((Real.measurable_exp.comp (measurable_energy p K x)).div hS).ennreal_ofReal
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const

private lemma measurable_realized {V : Type} [Fintype V] [DecidableEq V] (p : Parameters)
    (K : Profile V) : Measurable (fun z : Noise V => ((profileKernel p K).realized z).toMeasure) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hsum : Measurable (fun z : Noise V => ∑ x : Spin V, s.indicator
      (fun y => ENNReal.ofReal (Real.exp (profileEnergy p K z y) /
        ∑ w, Real.exp (profileEnergy p K z w))) x) :=
    Finset.measurable_fun_sum _ fun x _ => measurable_indicator_weight p K s x
  convert hsum using 1
  funext z
  exact realized_toMeasure_apply p K z hs

public theorem PermRealized : Parisi.PermRealizedStatement := by
  intro p V _ _ K
  exact (measurable_realized p K).subtype_mk

end Parisi.Permutations.Proofs
