module
public import Parisi.Retention.Statements.Measurable

namespace Parisi.Retention.Proofs

open MeasureTheory

private lemma boltzmann_apply_eq (V : Type) [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) (s : Set (Spin V)) :
    (boltzmann H : MeasureTheory.Measure (Spin V)) s =
      ∑ x : Spin V, s.indicator
        (fun z => ENNReal.ofReal (Real.exp (H z) / ∑ y : Spin V, Real.exp (H y))) x := by
  unfold boltzmann
  rw [MeasureTheory.Measure.coe_toProbabilityMeasure, PMF.toMeasure_apply_fintype]
  rfl

private lemma measurable_partition (V : Type) [Fintype V] [DecidableEq V] :
    Measurable fun H : Spin V → ℝ => ∑ y : Spin V, Real.exp (H y) :=
  Finset.measurable_fun_sum Finset.univ fun y _ => (measurable_pi_apply y).exp

private lemma measurable_term (V : Type) [Fintype V] [DecidableEq V]
    (s : Set (Spin V)) (x : Spin V) :
    Measurable fun H : Spin V → ℝ =>
      s.indicator (fun z => ENNReal.ofReal (Real.exp (H z) / ∑ y : Spin V, Real.exp (H y))) x := by
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_pi_apply x).exp.div (measurable_partition V))
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const

private lemma measurable_mass (V : Type) [Fintype V] [DecidableEq V] (s : Set (Spin V)) :
    Measurable fun H : Spin V → ℝ =>
      ∑ x : Spin V, s.indicator
        (fun z => ENNReal.ofReal (Real.exp (H z) / ∑ y : Spin V, Real.exp (H y))) x :=
  Finset.measurable_fun_sum Finset.univ fun x _ => measurable_term V s x

private lemma measurable_boltzmann_apply (V : Type) [Fintype V] [DecidableEq V]
    (s : Set (Spin V)) :
    Measurable fun H : Spin V → ℝ => (boltzmann H : MeasureTheory.Measure (Spin V)) s := by
  simp only [boltzmann_apply_eq]
  exact measurable_mass V s

public theorem retentionBoltzmann : Parisi.retentionBoltzmannStatement := by
  unfold Parisi.retentionBoltzmannStatement
  intro V _ _
  have hf : Measurable fun H : Spin V → ℝ => (boltzmann H : MeasureTheory.Measure (Spin V)) :=
    MeasureTheory.Measure.measurable_of_measurable_coe _ fun s _ =>
      measurable_boltzmann_apply V s
  exact hf.subtype_mk

end Parisi.Retention.Proofs
