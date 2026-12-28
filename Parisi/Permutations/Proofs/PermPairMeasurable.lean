module
public import Parisi.Permutations.Statements.Gibbs
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Parisi.Permutations.Proofs

open MeasureTheory

private lemma measurable_mass {V : Type} [Fintype V] [DecidableEq V] (σ : Spin V) :
    Measurable (fun G : Law (Spin V) => G.toMeasure.real {σ}) := by
  have h : Measurable (fun G : Law (Spin V) => G.toMeasure {σ}) :=
    (Measure.measurable_coe (measurableSet_singleton σ)).comp measurable_subtype_coe
  simpa only [measureReal_def] using h.ennreal_toReal

private lemma twoPoint_eq_sum {V : Type} [Fintype V] [DecidableEq V] (G : Law (Spin V)) (i j : V) :
    Parisi.twoPoint G i j =
      ∑ σ : Spin V, G.toMeasure.real {σ} * (Parisi.sign (σ i) * Parisi.sign (σ j)) := by
  unfold Parisi.twoPoint
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

private lemma measurable_twoPoint {V : Type} [Fintype V] [DecidableEq V] (i j : V) :
    Measurable (fun G : Law (Spin V) => Parisi.twoPoint G i j) := by
  have h : (fun G : Law (Spin V) => Parisi.twoPoint G i j) =
      fun G => ∑ σ : Spin V, G.toMeasure.real {σ} * (Parisi.sign (σ i) * Parisi.sign (σ j)) :=
    funext fun G => twoPoint_eq_sum G i j
  rw [h]
  exact Finset.measurable_sum _ fun σ _ => (measurable_mass σ).mul_const _

public theorem PermPairMeasurable : Parisi.PermPairMeasurableStatement := by
  classical
  intro V _ i j
  exact (measurable_twoPoint i j).pow_const 2

end Parisi.Permutations.Proofs
