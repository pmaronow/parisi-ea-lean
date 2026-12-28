module
public import Parisi.Stability.Statements.Moment
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.Stability.Proofs

private lemma replicas_pair_map {V : Type} (G : Law (Spin V)) :
    (replicas G).toMeasure.map (fun σ : ℕ → Spin V => (σ 0, σ 1)) =
      G.toMeasure.prod G.toMeasure := by
  have h : (replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure := rfl
  rw [h]
  exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => G.toMeasure) zero_ne_one

private lemma prod_singleton_apply {V : Type} [Fintype V] [DecidableEq V] (G : Law (Spin V))
    (p : Spin V × Spin V) :
    (G.toMeasure.prod G.toMeasure) {p} = G.toMeasure {p.1} * G.toMeasure {p.2} := by
  obtain ⟨a, b⟩ := p
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

private lemma pair_integral_eq_sum {V : Type} [Fintype V] [DecidableEq V] (G : Law (Spin V))
    (f : Spin V × Spin V → ℝ) :
    ∫ σ, f (σ 0, σ 1) ∂(replicas G).toMeasure =
      ∑ p : Spin V × Spin V, (G.toMeasure {p.1}).toReal * (G.toMeasure {p.2}).toReal * f p := by
  have hg : Measurable fun σ : ℕ → Spin V => (σ 0, σ 1) := by fun_prop
  have hi : Integrable f (G.toMeasure.prod G.toMeasure) := Integrable.of_finite
  rw [← integral_map hg.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    replicas_pair_map, integral_fintype hi]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [measureReal_def, prod_singleton_apply, ENNReal.toReal_mul, smul_eq_mul]

private lemma measurable_singleton_toReal {V : Type} [Fintype V] [DecidableEq V] (a : Spin V) :
    Measurable fun G : Law (Spin V) => (G.toMeasure {a}).toReal :=
  ((Measure.measurable_coe (measurableSet_singleton a)).comp measurable_subtype_coe).ennreal_toReal

private lemma measurable_pair_sum {V : Type} [Fintype V] [DecidableEq V]
    (f : Spin V × Spin V → ℝ) :
    Measurable fun G : Law (Spin V) =>
      ∑ p : Spin V × Spin V, (G.toMeasure {p.1}).toReal * (G.toMeasure {p.2}).toReal * f p :=
  Finset.measurable_fun_sum _ fun p _ =>
    ((measurable_singleton_toReal p.1).mul (measurable_singleton_toReal p.2)).mul_const _

public theorem stabilityPairMeasurable : Parisi.stabilityPairMeasurableStatement := by
  intro V _ _ f
  convert measurable_pair_sum (V := V) f using 1
  funext G
  exact pair_integral_eq_sum G f

end Parisi.Stability.Proofs
