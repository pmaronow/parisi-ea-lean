module
public import Parisi.CavityApproximation.Statements.LimitDerivative

namespace Parisi.CavityApproximation.Proofs

open Parisi

private theorem caQuot_sub_le (f g : ℝ → ℝ) (x u r : ℝ) (hu : 0 < u)
    (hfx : |f (x + u) - g (x + u)| ≤ r) (hx : |f x - g x| ≤ r) :
    |caQuot f x u - caQuot g x u| ≤ 2 * r / u := by
  unfold caQuot
  have h : (f (x + u) - f x) / u - (g (x + u) - g x) / u
      = ((f (x + u) - g (x + u)) - (f x - g x)) / u := by ring
  obtain ⟨h1, h2⟩ := abs_le.mp hfx
  obtain ⟨h3, h4⟩ := abs_le.mp hx
  have key : |(f (x + u) - g (x + u)) - (f x - g x)| ≤ 2 * r :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [h, abs_div, abs_of_pos hu]
  exact div_le_div_of_nonneg_right key hu.le

public theorem caSlopeCompare : Parisi.caSlopeCompareStatement := by
  unfold Parisi.caSlopeCompareStatement
  intro f g x u r hu hf hg h1 h2
  have hQ := caQuot_sub_le f g x u r hu h1 h2
  obtain ⟨a1, a2⟩ := abs_le.mp hf
  obtain ⟨b1, b2⟩ := abs_le.mp hg
  obtain ⟨q1, q2⟩ := abs_le.mp hQ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Parisi.CavityApproximation.Proofs
