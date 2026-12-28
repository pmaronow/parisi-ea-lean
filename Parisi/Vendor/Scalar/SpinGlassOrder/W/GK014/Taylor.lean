-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK014.Calc
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK014

open Filter MeasureTheory Set SpinGlass.BP.GK
open scoped ContDiff Topology

theorem contDiffOn_integral_of_taylor {P Ω : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace Ω] (hRID : RelativeIntegralDerivative) (hRTT : RelativeTaylorIntegral)
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set P} (hs : Convex ℝ s)
    (hsU : UniqueDiffOn ℝ s) (f : P → Ω → ℝ)
    (hsmooth : ∀ z : Ω, ContDiffOn ℝ ∞ (fun y ↦ f y z) s)
    (hC : ∀ n : ℕ, ∃ C : ℝ, ∀ z : Ω, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n (fun y ↦ f y z) s x‖ ≤ C)
    (hmeas : ∀ n : ℕ, ∀ x ∈ s,
      AEStronglyMeasurable (fun z ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y z) s x) μ) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ z, f x z ∂μ) s ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n (fun x ↦ ∫ z, f x z ∂μ) s x‖ ≤ C := by
  choose Cb hCb using hC
  have key : ∀ n : ℕ, HasFTaylorSeriesUpToOn n (fun x ↦ ∫ z, f x z ∂μ)
      (fun x k ↦ ∫ z, ftaylorSeriesWithin ℝ (fun y ↦ f y z) s x k ∂μ) s := by
    intro n
    refine hRTT hRID Ω P μ s n hs f (fun x z ↦ ftaylorSeriesWithin ℝ (fun y ↦ f y z) s x)
      (fun k _ ↦ Cb k) (fun z ↦ ?_) (fun k _ ↦ integrable_const (Cb k))
      (fun x hx k _ ↦ hmeas k x hx) (fun x hx k _ z ↦ hCb k z x hx)
    exact ((hsmooth z).of_le (by exact_mod_cast le_top)).ftaylorSeriesWithin hsU
  refine ⟨contDiffOn_infty.2 fun n ↦ (key n).contDiffOn, fun n ↦ ⟨Cb n * μ.real univ, ?_⟩⟩
  intro x hx
  rw [((key n).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hsU hx).symm]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z ↦ ?_)
  exact hCb n z x hx

end SpinGlass.W.GK014
