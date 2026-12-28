module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

private theorem oe_fa_coeff (W H K v Z R : ℝ) (hW : 16 ≤ W) (hHW : H ≤ W) (hH : 0 ≤ H)
    (hKW : K ≤ W) (hv : 1 ≤ v) (hR : 0 ≤ R) (hZ : 1 + 3*R ≤ Z) :
    3 + H*Z ≤ 2*(v*(W*Z)) ∧ v*K + H*Z ≤ 2*(v*(W*Z)) ∧ 6*R*H ≤ 2*(v*(W*Z)) := by
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hX : 0 ≤ W*Z := mul_nonneg hW0 hZ0
  have hXv : W*Z ≤ v*(W*Z) := le_mul_of_one_le_left hX hv
  have hWZ : W ≤ W*Z := le_mul_of_one_le_right hW0 hZ1
  have hHZ : H*Z ≤ W*Z := mul_le_mul_of_nonneg_right hHW hZ0
  have hKZ : K ≤ W*Z := le_trans hKW hWZ
  have h3 : 3 ≤ v*(W*Z) := by linarith
  have hHv : H*Z ≤ v*(W*Z) := le_trans hHZ hXv
  have hvK : v*K ≤ v*(W*Z) := mul_le_mul_of_nonneg_left hKZ hv0
  have h3R : 3*R*H ≤ Z*H := mul_le_mul_of_nonneg_right (by linarith) hH
  have hZH : Z*H ≤ v*(W*Z) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

private theorem oe_fa_core (a b z H W K v Z R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hH : 0 ≤ H) (hHW : H ≤ W) (hW : 16 ≤ W) (hKW : K ≤ W)
    (hv : 1 ≤ v) (hR : 0 ≤ R) (hZ : 1 + 3*R ≤ Z) :
    3*a + v*K*b + H*Z*(a+b) + H*(6*R*z) ≤ 2*(v*(W*Z)*(a+b+z)) := by
  obtain ⟨hA, hB, hC⟩ := oe_fa_coeff W H K v Z R hW hHW hH hKW hv hR hZ
  have e1 : (3 + H*Z)*a ≤ (2*(v*(W*Z)))*a := mul_le_mul_of_nonneg_right hA ha
  have e2 : (v*K + H*Z)*b ≤ (2*(v*(W*Z)))*b := mul_le_mul_of_nonneg_right hB hb
  have e3 : (6*R*H)*z ≤ (2*(v*(W*Z)))*z := mul_le_mul_of_nonneg_right hC hz
  linarith

public theorem oeFreeArithmetic : Parisi.oeFreeArithmeticStatement := by
  intro u o w h g f r H W K v R Z hu ho hw hh hg hf hr hH hHW16 hW16 hK hKW hv hR hZ
  have hHW : H ≤ W := by linarith
  have ha : 0 ≤ u*o := mul_nonneg hu ho
  have hb : 0 ≤ w*h*f := mul_nonneg (mul_nonneg hw hh) hf
  have hz : 0 ≤ w*g*f := mul_nonneg (mul_nonneg hw hg) hf
  have hc : 0 ≤ v*K*f := mul_nonneg (mul_nonneg (by linarith) hK) hf
  have hrf : v*K*r*f ≤ v*K*(w*h)*f := by
    have := mul_le_mul_of_nonneg_left hr hc
    linarith
  have core := oe_fa_core (u*o) (w*h*f) (w*g*f) H W K v Z R ha hb hz hH hHW hW16 hKW hv hR hZ
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

end Parisi.OddExpansion.Proofs
