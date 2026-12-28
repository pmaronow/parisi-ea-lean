module
public import Parisi.Regression.Statements.Approximation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

namespace Parisi.Regression.Proofs

private theorem regSeg_re_le (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * a + (1 - t) * b ≤ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

private theorem regSeg_exp_le (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * a + (1 - t) * b) ≤ Real.exp a + Real.exp b := by
  have h := Real.exp_le_exp.mpr (regSeg_re_le a b t ht0 ht1)
  rcases le_total a b with h' | h'
  · rw [max_eq_right h'] at h
    linarith [Real.exp_pos a]
  · rw [max_eq_left h'] at h
    linarith [Real.exp_pos b]

private theorem regSeg_hasDeriv (z w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * (z - w) + w))
      (Complex.exp ((t : ℂ) * (z - w) + w) * (z - w)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h2 := ((h1.mul_const (z - w)).add_const w).cexp
  convert h2 using 1
  rw [one_mul]

public theorem RegExpSegment : Parisi.RegExpSegmentStatement := by
  unfold Parisi.RegExpSegmentStatement
  intro z w
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => Complex.exp ((s : ℂ) * (z - w) + w))
        (Complex.exp ((t : ℂ) * (z - w) + w) * (z - w)) (Set.Icc (0 : ℝ) 1) t :=
    fun t _ => (regSeg_hasDeriv z w t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖Complex.exp ((t : ℂ) * (z - w) + w) * (z - w)‖ ≤
        ‖z - w‖ * (Real.exp z.re + Real.exp w.re) := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * (z - w) + w).re = t * z.re + (1 - t) * w.re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre]
    have hx := mul_le_mul_of_nonneg_left (regSeg_exp_le z.re w.re t ht0 ht1.le)
      (norm_nonneg (z - w))
    linarith [hx, mul_comm (Real.exp (t * z.re + (1 - t) * w.re)) ‖z - w‖]
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => Complex.exp ((s : ℂ) * (z - w) + w))
    (f' := fun t : ℝ => Complex.exp ((t : ℂ) * (z - w) + w) * (z - w))
    (C := ‖z - w‖ * (Real.exp z.re + Real.exp w.re)) hderiv hbound
  have e1 : ((1 : ℝ) : ℂ) * (z - w) + w = z := by push_cast; ring
  have e0 : ((0 : ℝ) : ℂ) * (z - w) + w = w := by push_cast; ring
  simp only [e1, e0] at key
  exact key

end Parisi.Regression.Proofs
