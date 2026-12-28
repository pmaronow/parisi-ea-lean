module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Filter Topology
open Parisi.ST.Ip

private theorem cap_aesm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) (m : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun q => min ((h q - m) ^ 2) (n : ℝ)) μ := by
  have hc : Continuous (fun x : ℝ => min ((x - m) ^ 2) (n : ℝ)) := by
    fun_prop
  exact hc.comp_aestronglyMeasurable hh

private theorem sq_centred_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {h : Ω → ℝ} (hh : MemLp h 2 μ) (m : ℝ) :
    Integrable (fun q => (h q - m) ^ 2) μ := by
  have h1 : MemLp (fun q => h q - m) 2 μ := hh.sub (memLp_const m)
  exact h1.integrable_sq

private theorem cap_bound {Ω : Type} (h : Ω → ℝ) (m : ℝ) (n : ℕ) (q : Ω) :
    ‖min ((h q - m) ^ 2) (n : ℝ)‖ ≤ (h q - m) ^ 2 := by
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg n))]
  exact min_le_left _ _

private theorem cap_tendsto (a : ℝ) :
    Tendsto (fun n : ℕ => min a (n : ℝ)) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  exact (min_eq_left hn).symm

public theorem StIpCapLimit : Parisi.StIpCapLimitStatement := by
  intro p d L s G m e _hprob hmem
  have hh : MemLp (fun q => G (readData e q)) 2 (stGibbs p s e) := hmem
  have hint : Integrable (fun q => (G (readData e q) - m) ^ 2) (stGibbs p s e) :=
    sq_centred_integrable hh m
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun q => min ((G (readData e q) - m) ^ 2) (n : ℝ))
        (stGibbs p s e) :=
    fun n => cap_aesm hh.aestronglyMeasurable m n
  have hbound : ∀ n : ℕ, ∀ᵐ q ∂(stGibbs p s e),
      ‖min ((G (readData e q) - m) ^ 2) (n : ℝ)‖ ≤ (G (readData e q) - m) ^ 2 :=
    fun n => Filter.Eventually.of_forall fun q => cap_bound (fun q => G (readData e q)) m n q
  have hlim : ∀ᵐ q ∂(stGibbs p s e),
      Tendsto (fun n : ℕ => min ((G (readData e q) - m) ^ 2) (n : ℝ)) atTop
        (𝓝 ((G (readData e q) - m) ^ 2)) :=
    Filter.Eventually.of_forall fun q => cap_tendsto _
  exact tendsto_integral_of_dominated_convergence (fun q => (G (readData e q) - m) ^ 2)
    hmeas hint hbound hlim

end Parisi.SingleTransfer.Proofs
