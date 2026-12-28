module
public import Parisi.PinCoefficients.Statements.Moment
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory Filter Topology

private theorem eventually_le_nat_cast (w : ℝ) : ∀ᶠ k : ℕ in atTop, w ≤ (k : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  filter_upwards [Filter.eventually_ge_atTop n] with k hk
  exact (hn.trans_le (Nat.cast_le.mpr hk)).le

private theorem aecover_sublevel_nat {X : Type} [MeasurableSpace X] (P : Measure X)
    (g : X → ℝ) (hg : Measurable g) :
    AECover P atTop (fun k : ℕ => {x | g x ≤ (k : ℝ)}) :=
  ⟨ae_of_all _ fun x => (eventually_le_nat_cast (g x)).mono fun _ hk => hk,
    fun _ => measurableSet_le hg measurable_const⟩

public theorem PCMomLimit : Parisi.PCMomLimitStatement := by
  intro X Y _ _ P μ r W f a hr hW hWi hf hk
  have hcov : AECover P atTop (fun k : ℕ => {x | W (r x) ≤ (k : ℝ)}) :=
    aecover_sublevel_nat P (fun x => W (r x)) (hW.comp hr)
  have hcovY : AECover μ atTop (fun k : ℕ => {y | W y ≤ (k : ℝ)}) :=
    aecover_sublevel_nat μ W hW
  have hY : Tendsto (fun k : ℕ => ∫ y in {y | W y ≤ (k : ℝ)}, W y ∂μ) atTop
      (𝓝 (∫ y, W y ∂μ)) :=
    hcovY.integral_tendsto_of_countably_generated hWi
  have hX : Tendsto (fun k : ℕ => ∫ x in {x | W (r x) ≤ (k : ℝ)}, f x ∂P) atTop
      (𝓝 ((∫ y, W y ∂μ) * a)) := by
    refine (hY.mul_const a).congr' ?_
    exact Eventually.of_forall fun k => (hk k).2.symm
  have hfi : Integrable f P :=
    hcov.integrable_of_integral_tendsto_of_nonneg_ae _ (fun k => (hk k).1)
      (ae_of_all _ hf) hX
  exact ⟨hfi, hcov.integral_eq_of_tendsto _ hfi hX⟩

end Parisi.PinCoefficients.Proofs
