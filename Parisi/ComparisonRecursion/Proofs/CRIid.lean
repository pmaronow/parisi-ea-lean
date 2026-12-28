module
public import Parisi.ComparisonRecursion.Statements.Expect
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Parisi.ComparisonRecursion.Proofs

open MeasureTheory

private def extendTuple {X : Type} (x0 : X) (n : ℕ) (ρ : Finset.range n → X) : ℕ → X :=
  fun i => if h : i < n then ρ ⟨i, Finset.mem_range.mpr h⟩ else x0

private theorem measurable_mass {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) : Measurable fun G : Parisi.Law X => (G.toMeasure {x}).toReal :=
  ((Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe).ennreal_toReal

private theorem integral_replicas_eq {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (x0 : X) (n : ℕ) (F : (ℕ → X) → ℝ)
    (hF : ∀ σ τ : ℕ → X, (∀ i < n, σ i = τ i) → F σ = F τ) (G : Parisi.Law X) :
    ∫ σ, F σ ∂(Parisi.replicas G).toMeasure =
      ∑ ρ : Finset.range n → X,
        (∏ i : Finset.range n, (G.toMeasure {ρ i}).toReal) * F (extendTuple x0 n ρ) := by
  classical
  have hpt : ∀ σ : ℕ → X,
      F σ = (fun ρ : Finset.range n → X => F (extendTuple x0 n ρ)) ((Finset.range n).restrict σ) := by
    intro σ
    apply hF
    intro i hi
    simp [extendTuple, hi, Finset.restrict]
  have hmeasf : Measurable (fun ρ : Finset.range n → X => F (extendTuple x0 n ρ)) :=
    measurable_of_countable _
  have hmr : Measurable (fun σ : ℕ → X => (Finset.range n).restrict σ) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  have hrep : (Parisi.replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure :=
    Measure.coe_toProbabilityMeasure _
  rw [hrep]
  calc ∫ σ, F σ ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure)
      = ∫ σ, (fun ρ : Finset.range n → X => F (extendTuple x0 n ρ)) ((Finset.range n).restrict σ)
          ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure) := by
        congr 1
        funext σ
        exact hpt σ
    _ = ∫ ρ, F (extendTuple x0 n ρ)
          ∂((Measure.infinitePi fun _ : ℕ => G.toMeasure).map (Finset.range n).restrict) :=
        (integral_map hmr.aemeasurable hmeasf.aestronglyMeasurable).symm
    _ = ∫ ρ, F (extendTuple x0 n ρ) ∂(Measure.pi fun _ : Finset.range n => G.toMeasure) := by
        rw [Measure.infinitePi_map_restrict]
    _ = ∑ ρ : Finset.range n → X,
          (∏ i : Finset.range n, (G.toMeasure {ρ i}).toReal) * F (extendTuple x0 n ρ) := by
        rw [integral_fintype Integrable.of_finite]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

public theorem CRIid : Parisi.CRIidStatement := by
  unfold Parisi.CRIidStatement
  intro _ d L n F hF
  have hfun : (fun G : Parisi.Law (Parisi.Spin (Parisi.Torus d L)) =>
      ∫ σ, F σ ∂(Parisi.replicas G).toMeasure) =
      fun G => ∑ ρ : Finset.range n → Parisi.Spin (Parisi.Torus d L),
        (∏ i : Finset.range n, (G.toMeasure {ρ i}).toReal) *
          F (extendTuple (fun _ => false) n ρ) :=
    funext fun G => integral_replicas_eq (fun _ => false) n F hF G
  rw [hfun]
  exact Finset.measurable_sum _ fun ρ _ =>
    (Finset.measurable_prod _ fun i _ => measurable_mass (ρ i)).mul_const _

end Parisi.ComparisonRecursion.Proofs
