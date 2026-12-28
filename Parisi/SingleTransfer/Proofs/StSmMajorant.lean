module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.ST Parisi.ST.Sm

variable {d : Dim} {L : Side}

private instance instIsProbabilityMu (d : Dim) (L : Side) : IsProbabilityMeasure (μ d L) := by
  unfold μ
  infer_instance

private theorem rot_slice_measurable (Z : Finset (Col d L)) (θ : ℝ) (w : W d L) :
    Measurable (fun y : W d L => rot Z θ w y) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ Z
  · simp only [rot, h, ↓reduceIte]
    fun_prop
  · simp only [rot, h, ↓reduceIte]
    fun_prop

private theorem rot_pair_measurable (Z : Finset (Col d L)) (θ : ℝ) :
    Measurable (fun x : W d L × W d L => rot Z θ x.1 x.2) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ Z
  · simp only [rot, h, ↓reduceIte]
    fun_prop
  · simp only [rot, h, ↓reduceIte]
    fun_prop

private theorem sq_measurable {f : Obs d L} (hmx : Measurable (mx f)) :
    Measurable (fun w : W d L => mx f w ^ 2) :=
  hmx.pow_const 2

private theorem sq_integrand_measurable (Z : Finset (Col d L)) (θ : ℝ) {f : Obs d L}
    (hmx : Measurable (mx f)) :
    Measurable (fun x : W d L × W d L => mx f (rot Z θ x.1 x.2) ^ 2) :=
  (sq_measurable hmx).comp (rot_pair_measurable Z θ)

private theorem avg_sq_measurable (Z : Finset (Col d L)) (θ : ℝ) {f : Obs d L}
    (hmx : Measurable (mx f)) :
    Measurable (fun w : W d L => ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L) :=
  (sq_integrand_measurable Z θ hmx).stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_sq_le (a B : ℝ) (h : a ^ 2 ≤ B) : ‖a ^ 2‖ ≤ B := by
  rw [Real.norm_of_nonneg (sq_nonneg a)]
  exact h

private theorem slice_sq_integrable (Z : Finset (Col d L)) (θ : ℝ) {f : Obs d L}
    (B : ℝ) (hmx : Measurable (mx f)) (hB : ∀ w, mx f w ^ 2 ≤ B) (w : W d L) :
    Integrable (fun y => mx f (rot Z θ w y) ^ 2) (μ d L) := by
  have hm : Measurable (fun y : W d L => mx f (rot Z θ w y) ^ 2) :=
    (sq_measurable hmx).comp (rot_slice_measurable Z θ w)
  exact Integrable.of_bound hm.aestronglyMeasurable B
    (ae_of_all _ fun y => norm_sq_le _ B (hB _))

private theorem avg_sq_le (Z : Finset (Col d L)) (θ : ℝ) {f : Obs d L}
    (B : ℝ) (hmx : Measurable (mx f)) (hB : ∀ w, mx f w ^ 2 ≤ B) (w : W d L) :
    ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L ≤ B := by
  calc ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L
      ≤ ∫ _y, B ∂μ d L :=
        MeasureTheory.integral_mono (slice_sq_integrable Z θ B hmx hB w)
          (integrable_const B) (fun y => hB _)
    _ = B := by simp [integral_const]

public theorem StSmMajorant : Parisi.StSmMajorantStatement := by
  unfold Parisi.StSmMajorantStatement
  intro d L Z θ f hmx hB
  obtain ⟨B, hB⟩ := hB
  refine ⟨?_, ⟨ratio θ ^ 2 * B, ?_⟩, ?_, ?_⟩
  · exact measurable_const.mul (avg_sq_measurable Z θ hmx)
  · intro w
    show ratio θ ^ 2 * ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L ≤ ratio θ ^ 2 * B
    exact mul_le_mul_of_nonneg_left (avg_sq_le Z θ B hmx hB w) (sq_nonneg _)
  · intro w
    show 0 ≤ ratio θ ^ 2 * ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L
    exact mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun y => sq_nonneg _)
  · intro w
    exact slice_sq_integrable Z θ B hmx hB w

end Parisi.SingleTransfer.Proofs
