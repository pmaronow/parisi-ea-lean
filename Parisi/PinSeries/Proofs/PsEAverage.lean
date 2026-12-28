module
public import Parisi.PinSeries.Statements.Expansion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private theorem bin_nonneg_aux (n k : ℕ) : 0 ≤ Parisi.Spatial.bin n k := by
  unfold Parisi.Spatial.bin
  exact Nat.cast_nonneg _

private theorem psEAverage_aux {X : Type} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (u v : ℕ → X → ℝ) (f g : X → ℝ)
    (hu : ∀ k, Integrable (u k) μ) (hg : Integrable g μ)
    (hdom : ∀ k ω, |u k ω| ≤ v k ω)
    (hfs : ∀ ω, HasSum (fun k => Parisi.Spatial.bin n k * u k ω) (f ω))
    (hgs : ∀ ω, HasSum (fun k => Parisi.Spatial.bin n k * v k ω) (g ω)) :
    HasSum (fun k => ∫ ω, Parisi.Spatial.bin n k * u k ω ∂μ) (∫ ω, f ω ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun k ω => Parisi.Spatial.bin n k * u k ω)
    (f := f) (fun k ω => Parisi.Spatial.bin n k * v k ω) ?_ ?_ ?_ ?_ ?_
  · intro k
    exact ((hu k).const_mul (Parisi.Spatial.bin n k)).aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bin_nonneg_aux n k)]
    exact mul_le_mul_of_nonneg_left (hdom k ω) (bin_nonneg_aux n k)
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    exact (hgs ω).summable
  · exact hg.congr (Filter.Eventually.of_forall (fun ω => ((hgs ω).tsum_eq).symm))
  · exact Filter.Eventually.of_forall hfs

public theorem PsEAverage : Parisi.PsEAverageStatement := by
  unfold Parisi.PsEAverageStatement
  intro X _ μ n u v f g hu hv hf hg hdom hfs hgs
  have h := psEAverage_aux μ n u v f g hu hg hdom hfs hgs
  have e : ∀ k, ∫ ω, Parisi.Spatial.bin n k * u k ω ∂μ =
      Parisi.Spatial.bin n k * ∫ ω, u k ω ∂μ :=
    fun k => integral_const_mul _ _
  simpa only [e] using h

end Parisi.PinSeries.Proofs
