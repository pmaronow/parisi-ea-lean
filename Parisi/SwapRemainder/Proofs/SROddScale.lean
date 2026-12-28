module
public import Parisi.SwapRemainder.Statements.OddTail

namespace Parisi.SwapRemainder.Proofs

private theorem sro_scale_core (W T T' H f o w r u v e X A : ℝ)
    (hW : 0 ≤ W) (hT : 0 ≤ T) (hTT : T ≤ T') (hH : 0 ≤ H) (hf : 0 ≤ f)
    (ho : 0 ≤ o) (hw : 0 ≤ w) (hr : 0 ≤ r) (hA : 6 ≤ A)
    (hu : u ≤ 2 * w * f) (hv : v ≤ 3 * w * f) (he : e ≤ 3 * r * o)
    (hX : X ≤ W * T * (H * (u + v) + e)) :
    X ≤ A * W * T' * (r * o + w * H * f) := by
  have hwHf : 0 ≤ w * H * f := mul_nonneg (mul_nonneg hw hH) hf
  have hro : 0 ≤ r * o := mul_nonneg hr ho
  have h1 : H * u ≤ H * (2 * w * f) := mul_le_mul_of_nonneg_left hu hH
  have h2 : H * v ≤ H * (3 * w * f) := mul_le_mul_of_nonneg_left hv hH
  have hB1 : H * (u + v) + e ≤ 5 * (w * H * f) + 3 * (r * o) := by
    have h3 : H * (2 * w * f) + H * (3 * w * f) = 5 * (w * H * f) := by ring
    have h4 : H * (u + v) = H * u + H * v := by ring
    have h5 : 3 * r * o = 3 * (r * o) := by ring
    linarith
  have hB2 : 5 * (w * H * f) + 3 * (r * o) ≤ 6 * (r * o + w * H * f) := by
    linarith
  have hB2nn : 0 ≤ 5 * (w * H * f) + 3 * (r * o) := by linarith
  have hG : 0 ≤ r * o + w * H * f := by linarith
  have hWT : 0 ≤ W * T := mul_nonneg hW hT
  have hWT' : 0 ≤ W * T' := mul_nonneg hW (le_trans hT hTT)
  have hQG : 0 ≤ W * T' * (r * o + w * H * f) := mul_nonneg hWT' hG
  calc X ≤ W * T * (H * (u + v) + e) := hX
    _ ≤ W * T * (5 * (w * H * f) + 3 * (r * o)) :=
        mul_le_mul_of_nonneg_left hB1 hWT
    _ ≤ W * T' * (5 * (w * H * f) + 3 * (r * o)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTT hW) hB2nn
    _ ≤ W * T' * (6 * (r * o + w * H * f)) :=
        mul_le_mul_of_nonneg_left hB2 hWT'
    _ = 6 * (W * T' * (r * o + w * H * f)) := by ring
    _ ≤ A * (W * T' * (r * o + w * H * f)) :=
        mul_le_mul_of_nonneg_right hA hQG
    _ = A * W * T' * (r * o + w * H * f) := by ring

private theorem sro_wordCost_six (C : ℝ) (n m : ℕ) :
    Parisi.Spatial.wordCost (6 * C) n m = 6 ^ (4 * m) * Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  rw [show 6 * C * ((n + m : ℕ) : ℝ) = 6 * (C * ((n + m : ℕ) : ℝ)) by ring, mul_pow]

public theorem SROddScale : Parisi.SROddScaleStatement := by
  unfold Parisi.SROddScaleStatement
  intro p C d L i F m n j R s X u v e hC hm hrad hw2 hwR2 hosc hu hv he hX
  have hH : 0 ≤ Parisi.Spatial.hMoment p d L i m := by
    unfold Parisi.Spatial.hMoment
    exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  have hf : 0 ≤ Parisi.Spatial.rms p i F := Real.sqrt_nonneg _
  have hw : 0 ≤ Parisi.Spatial.w d j := by linarith
  have hr : 0 ≤ Parisi.Spatial.wRow d j := by linarith
  have hW : 0 ≤ Parisi.Spatial.wordCost C n m := by
    unfold Parisi.Spatial.wordCost
    exact pow_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) _
  have hT : 0 ≤ (1 + (Parisi.Spatial.radius s : ℝ)) ^ m := by positivity
  have hrad' : (Parisi.Spatial.radius s : ℝ) ≤ 3 * (R : ℝ) := by
    have : (Parisi.Spatial.radius s : ℝ) ≤ ((3 * R : ℕ) : ℝ) := by exact_mod_cast hrad
    push_cast at this
    exact this
  have hTT : (1 + (Parisi.Spatial.radius s : ℝ)) ^ m ≤ (1 + 3 * (R : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have hA : (6 : ℝ) ≤ 6 ^ (4 * m) := le_self_pow₀ (by norm_num) (by omega)
  have hsix := sro_wordCost_six C n m
  unfold Parisi.Spatial.tailSize
  rw [hsix]
  exact sro_scale_core _ _ _ _ _ _ _ _ _ _ _ _ _ hW hT hTT hH hf hosc hw hr hA
    hu hv he hX

end Parisi.SwapRemainder.Proofs
