module
public import Parisi.PinnedPairing.Statements.Expectations
public import Mathlib.Probability.ProductMeasure

namespace Parisi.PinnedPairing.Proofs

open MeasureTheory

private def extendTuple {X : Type} (x0 : X) (n : ℕ) (t : ↥(Finset.range n) → X) : ℕ → X :=
  fun i => if h : i ∈ Finset.range n then t ⟨i, h⟩ else x0

private theorem extendTuple_restrict {X : Type} (x0 : X) (n : ℕ) (σ : ℕ → X) :
    ∀ i < n, extendTuple x0 n ((Finset.range n).restrict σ) i = σ i := by
  intro i hi
  have hmem : i ∈ Finset.range n := Finset.mem_range.mpr hi
  simp [extendTuple, Finset.restrict, hmem]

private def tupleFn {X : Type} (U : (ℕ → X) → ℝ) (x0 : X) (n : ℕ)
    (t : ↥(Finset.range n) → X) : ℝ :=
  U (extendTuple x0 n t)

private theorem first_factor {X : Type} (U : (ℕ → X) → ℝ) (x0 : X) (n : ℕ)
    (hU : ∀ σ τ : ℕ → X, (∀ i < n, σ i = τ i) → U σ = U τ) (σ : ℕ → X) :
    U σ = tupleFn U x0 n ((Finset.range n).restrict σ) :=
  hU σ (extendTuple x0 n ((Finset.range n).restrict σ))
    (fun i hi => (extendTuple_restrict x0 n σ i hi).symm)

private theorem measurable_tupleFn {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (U : (ℕ → X) → ℝ) (x0 : X) (n : ℕ) :
    Measurable (tupleFn U x0 n) :=
  measurable_of_finite _

private theorem measurable_of_first {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (U : (ℕ → X) → ℝ) (x0 : X) (n : ℕ)
    (hU : ∀ σ τ : ℕ → X, (∀ i < n, σ i = τ i) → U σ = U τ) : Measurable U := by
  have hfun : U = fun σ => tupleFn U x0 n ((Finset.range n).restrict σ) :=
    funext (first_factor U x0 n hU)
  rw [hfun]
  exact (measurable_tupleFn U x0 n).comp (Finset.measurable_restrict _)

private theorem bounded_of_first {X : Type} [Fintype X] (U : (ℕ → X) → ℝ) (x0 : X) (n : ℕ)
    (hU : ∀ σ τ : ℕ → X, (∀ i < n, σ i = τ i) → U σ = U τ) :
    ∃ M : ℝ, ∀ σ, |U σ| ≤ M := by
  refine ⟨∑ t, |tupleFn U x0 n t|, fun σ => ?_⟩
  rw [first_factor U x0 n hU σ]
  exact Finset.single_le_sum (f := fun t => |tupleFn U x0 n t|)
    (fun t _ => abs_nonneg _) (Finset.mem_univ _)

private theorem measurable_mass {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) : Measurable (fun G : ProbabilityMeasure X => G.toMeasure {x}) :=
  (Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe

private theorem measurable_pi_mass {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {ι : Type} [Fintype ι] (t : ι → X) :
    Measurable (fun G : ProbabilityMeasure X =>
      (Measure.pi fun _ : ι => G.toMeasure) {t}) := by
  have h : (fun G : ProbabilityMeasure X => (Measure.pi fun _ : ι => G.toMeasure) {t})
      = fun G => ∏ i, G.toMeasure {t i} :=
    funext fun G => Measure.pi_singleton _ t
  rw [h]
  exact Finset.measurable_prod Finset.univ (fun i _ => measurable_mass (t i))

private theorem replica_integral_eq {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (U : (ℕ → X) → ℝ) (x0 : X) (n : ℕ)
    (hU : ∀ σ τ : ℕ → X, (∀ i < n, σ i = τ i) → U σ = U τ) (G : ProbabilityMeasure X) :
    ∫ σ, U σ ∂(Parisi.replicas G).toMeasure =
      ∑ t : ↥(Finset.range n) → X,
        ((Measure.pi fun _ : ↥(Finset.range n) => G.toMeasure) {t}).toReal *
          tupleFn U x0 n t := by
  show ∫ σ, U σ ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure) = _
  have h2 : ∫ σ, U σ ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure)
      = ∫ σ, tupleFn U x0 n ((Finset.range n).restrict σ)
          ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure) :=
    integral_congr_ae (Filter.Eventually.of_forall (first_factor U x0 n hU))
  rw [h2, integral_restrict_infinitePi (μ := fun _ : ℕ => G.toMeasure)
    (hf := (measurable_tupleFn U x0 n).aestronglyMeasurable)]
  have hint : Integrable (tupleFn U x0 n)
      (Measure.pi fun _ : ↥(Finset.range n) => G.toMeasure) :=
    Integrable.of_finite
  rw [integral_fintype hint]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [measureReal_def, smul_eq_mul]

private theorem measurable_replica_integral {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (U : (ℕ → X) → ℝ) (x0 : X) (n : ℕ)
    (hU : ∀ σ τ : ℕ → X, (∀ i < n, σ i = τ i) → U σ = U τ) :
    Measurable (fun G : ProbabilityMeasure X => ∫ σ, U σ ∂(Parisi.replicas G).toMeasure) := by
  simp only [replica_integral_eq U x0 n hU]
  refine Finset.measurable_sum Finset.univ fun t _ => ?_
  exact (ENNReal.measurable_toReal.comp (measurable_pi_mass t)).mul_const _

public theorem ppCylinder : Parisi.ppCylinderStatement := by
  unfold Parisi.ppCylinderStatement
  intro d L n U hU
  have hU' : ∀ σ τ : ℕ → Parisi.Spin (Parisi.Torus d L),
      (∀ i < n, σ i = τ i) → U σ = U τ := hU
  have x0 : Parisi.Spin (Parisi.Torus d L) := fun _ => true
  exact ⟨measurable_of_first U x0 n hU', bounded_of_first U x0 n hU',
    measurable_replica_integral U x0 n hU'⟩

end Parisi.PinnedPairing.Proofs
