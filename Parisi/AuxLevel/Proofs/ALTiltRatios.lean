module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open MeasureTheory
open Parisi.Spatial

private lemma tilt_absIntMul {α : Type*} [MeasurableSpace α] (μ : Measure α) (W g : α → ℝ)
    (C : ℝ) (hW : Integrable W μ) (hpos : ∀ y, 0 ≤ W y) (hg : ∀ y, |g y| ≤ C) :
    |∫ y, W y * g y ∂μ| ≤ C * ∫ y, W y ∂μ := by
  have hint : Integrable (fun y => C * W y) μ := hW.const_mul C
  have key : ‖∫ y, W y * g y ∂μ‖ ≤ ∫ y, C * W y ∂μ := by
    refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos y), mul_comm C (W y)]
    exact mul_le_mul_of_nonneg_left (hg y) (hpos y)
  rw [integral_const_mul, Real.norm_eq_abs] at key
  exact key

private lemma tilt_abs_prod {a p q : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) : |a * p * q| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_of_pos ha0]
  have h0 : 0 ≤ |p| * |q| := mul_nonneg (abs_nonneg p) (abs_nonneg q)
  have h2 : |p| * |q| ≤ 1 := by
    have := mul_le_mul hp hq (abs_nonneg q) zero_le_one
    linarith
  have h3 : 0 ≤ (1 - a) * (|p| * |q|) := mul_nonneg (sub_nonneg.2 ha1) h0
  nlinarith

private lemma tilt_comb {a A p q M : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hA : |A| ≤ M)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) : |A + a * p * q| ≤ M + 1 := by
  have h1 := tilt_abs_prod ha0 ha1 hp hq
  calc |A + a * p * q| ≤ |A| + |a * p * q| := abs_add_le _ _
    _ ≤ M + 1 := by linarith

private lemma tilt_W_nonneg {d : Dim} {L : Side} (a : ℝ) (f : Vec d L → ℝ) (x y : Vec d L) :
    0 ≤ alW a f x y := by
  unfold alW
  exact Real.exp_nonneg _

public theorem ALTiltRatios : Parisi.ALTiltRatiosStatement := by
  intro d L n a f ha0 ha1 _hf hb hfin
  unfold alBounds at hb
  obtain ⟨hD, hDD⟩ := hb
  unfold alFinite at hfin
  refine ⟨fun i x => ?_, fun i j x => ?_⟩
  · have h := tilt_absIntMul _ (alW a f x) (fun y => alD f i (alStep x y)) 1 (hfin x).1
      (fun y => tilt_W_nonneg a f x y) (fun y => hD i (alStep x y))
    rw [one_mul] at h
    exact h
  · have h := tilt_absIntMul _ (alW a f x)
      (fun y => alDD f i j (alStep x y) + a * alD f i (alStep x y) * alD f j (alStep x y))
      (2 * ((n : ℝ) + 1) + 1) (hfin x).1 (fun y => tilt_W_nonneg a f x y)
      (fun y => tilt_comb ha0 ha1 (hDD i j (alStep x y)) (hD i (alStep x y)) (hD j (alStep x y)))
    exact h

end Parisi.AuxLevel.Proofs
