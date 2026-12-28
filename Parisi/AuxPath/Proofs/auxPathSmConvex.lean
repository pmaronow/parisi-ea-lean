module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Set MeasureTheory

private lemma integrable_exp_sub_log {A : Type} [MeasurableSpace A] (μ : Measure A) [NeZero μ]
    (f : A → ℝ) (hf : Integrable (fun a => Real.exp (f a)) μ) :
    Integrable (fun a => Real.exp (f a - Real.log (∫ b, Real.exp (f b) ∂μ))) μ ∧
      ∫ a, Real.exp (f a - Real.log (∫ b, Real.exp (f b) ∂μ)) ∂μ = 1 := by
  have hpos : 0 < ∫ b, Real.exp (f b) ∂μ := integral_exp_pos hf
  have hfun : (fun a => Real.exp (f a - Real.log (∫ b, Real.exp (f b) ∂μ))) =
      fun a => Real.exp (f a) / (∫ b, Real.exp (f b) ∂μ) := by
    funext a
    rw [Real.exp_sub, Real.exp_log hpos]
  rw [hfun]
  refine ⟨hf.div_const _, ?_⟩
  rw [integral_div, div_self hpos.ne']

private lemma pointwise_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type} (F : A → E → ℝ) (m : ℝ) (hm : 0 < m) (a : A) (lx ly : ℝ)
    (x y : E) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1)
    (hF : ConvexOn ℝ univ (F a)) :
    Real.exp (m * F a (c • x + d • y)) ≤
      Real.exp (c * lx + d * ly) *
        (c * Real.exp (m * F a x - lx) + d * Real.exp (m * F a y - ly)) := by
  have h0 : F a (c • x + d • y) ≤ c • F a x + d • F a y :=
    hF.2 (mem_univ x) (mem_univ y) hc hd hcd
  have h0' : F a (c • x + d • y) ≤ c * F a x + d * F a y := by
    simpa only [smul_eq_mul] using h0
  have h1 : m * F a (c • x + d • y) ≤ c * (m * F a x) + d * (m * F a y) := by
    calc m * F a (c • x + d • y) ≤ m * (c * F a x + d * F a y) :=
          mul_le_mul_of_nonneg_left h0' hm.le
      _ = c * (m * F a x) + d * (m * F a y) := by ring
  have h3 : Real.exp (c * (m * F a x - lx) + d * (m * F a y - ly)) ≤
      c * Real.exp (m * F a x - lx) + d * Real.exp (m * F a y - ly) := by
    have h3' := convexOn_exp.2 (mem_univ (m * F a x - lx)) (mem_univ (m * F a y - ly))
      hc hd hcd
    simpa only [smul_eq_mul] using h3'
  calc Real.exp (m * F a (c • x + d • y))
      ≤ Real.exp (c * (m * F a x) + d * (m * F a y)) := Real.exp_le_exp.2 h1
    _ = Real.exp (c * lx + d * ly) *
          Real.exp (c * (m * F a x - lx) + d * (m * F a y - ly)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (c * lx + d * ly) *
          (c * Real.exp (m * F a x - lx) + d * Real.exp (m * F a y - ly)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

private lemma integral_convex_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type} [MeasurableSpace A] (μ : Measure A) [NeZero μ] (F : A → E → ℝ) (m : ℝ)
    (hm : 0 < m) (hconv : ∀ a, ConvexOn ℝ univ (F a))
    (hint : ∀ x, Integrable (fun a => Real.exp (m * F a x)) μ)
    (x y : E) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) :
    ∫ a, Real.exp (m * F a (c • x + d • y)) ∂μ ≤
      Real.exp (c * Real.log (∫ a, Real.exp (m * F a x) ∂μ) +
        d * Real.log (∫ a, Real.exp (m * F a y) ∂μ)) := by
  obtain ⟨hf1, hf2⟩ := integrable_exp_sub_log μ (fun a => m * F a x) (hint x)
  obtain ⟨hg1, hg2⟩ := integrable_exp_sub_log μ (fun a => m * F a y) (hint y)
  have hR : Integrable (fun a => Real.exp (c * Real.log (∫ a, Real.exp (m * F a x) ∂μ) +
      d * Real.log (∫ a, Real.exp (m * F a y) ∂μ)) *
      (c * Real.exp (m * F a x - Real.log (∫ a, Real.exp (m * F a x) ∂μ)) +
        d * Real.exp (m * F a y - Real.log (∫ a, Real.exp (m * F a y) ∂μ)))) μ :=
    ((hf1.const_mul c).add (hg1.const_mul d)).const_mul _
  have hval : ∫ a, Real.exp (c * Real.log (∫ a, Real.exp (m * F a x) ∂μ) +
      d * Real.log (∫ a, Real.exp (m * F a y) ∂μ)) *
      (c * Real.exp (m * F a x - Real.log (∫ a, Real.exp (m * F a x) ∂μ)) +
        d * Real.exp (m * F a y - Real.log (∫ a, Real.exp (m * F a y) ∂μ))) ∂μ =
      Real.exp (c * Real.log (∫ a, Real.exp (m * F a x) ∂μ) +
        d * Real.log (∫ a, Real.exp (m * F a y) ∂μ)) := by
    rw [integral_const_mul, integral_add ((hf1).const_mul c) ((hg1).const_mul d),
      integral_const_mul, integral_const_mul, hf2, hg2, mul_one, mul_one, hcd, mul_one]
  calc ∫ a, Real.exp (m * F a (c • x + d • y)) ∂μ
      ≤ ∫ a, Real.exp (c * Real.log (∫ a, Real.exp (m * F a x) ∂μ) +
          d * Real.log (∫ a, Real.exp (m * F a y) ∂μ)) *
          (c * Real.exp (m * F a x - Real.log (∫ a, Real.exp (m * F a x) ∂μ)) +
            d * Real.exp (m * F a y - Real.log (∫ a, Real.exp (m * F a y) ∂μ))) ∂μ :=
        integral_mono (hint _) hR (fun a => pointwise_bound F m hm a _ _ x y c d hc hd hcd
          (hconv a))
    _ = _ := hval

public theorem auxPathSmConvex : Parisi.auxPathSmConvexStatement := by
  unfold Parisi.auxPathSmConvexStatement
  intro E _ _ A _ μ _ F m hm hconv hint
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ c d hc hd hcd
  have hZ := integral_convex_le μ F m hm hconv hint x y c d hc hd hcd
  have hpos : 0 < ∫ a, Real.exp (m * F a (c • x + d • y)) ∂μ := integral_exp_pos (hint _)
  have hlog := (Real.log_le_iff_le_exp hpos).2 hZ
  simp only [smul_eq_mul]
  calc Real.log (∫ a, Real.exp (m * F a (c • x + d • y)) ∂μ) / m
      ≤ (c * Real.log (∫ a, Real.exp (m * F a x) ∂μ) +
          d * Real.log (∫ a, Real.exp (m * F a y) ∂μ)) / m := by gcongr
    _ = c * (Real.log (∫ a, Real.exp (m * F a x) ∂μ) / m) +
          d * (Real.log (∫ a, Real.exp (m * F a y) ∂μ) / m) := by ring

end Parisi.AuxPath.Proofs
