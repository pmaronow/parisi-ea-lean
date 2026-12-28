module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private lemma log_dim_nonneg (d : Dim) : 0 ≤ Real.log (d.val : ℝ) := by
  apply Real.log_nonneg
  have h : (1:ℕ) ≤ d.val := d.pos
  exact_mod_cast h

private lemma sixty_le_hundred (m : ℕ) (hm : 1 ≤ m) : 60 * m^3 ≤ 100 * m^4 := by
  have h3 : m^3 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith [h3, Nat.zero_le (m^4)]

public theorem OiVExtend : Parisi.oiVExtendStatement := by
  unfold Parisi.oiVExtendStatement extended regime
  intro d A m b n v R t r hext hn hv hr
  obtain ⟨⟨hA, hm, hn1, hpin, hnA, hbA⟩, hv1, hvA, _⟩ := hext
  have hm1 : 1 ≤ m := by omega
  have hlog : 0 ≤ Real.log (d.val : ℝ) := log_dim_nonneg d
  have h60 : 60 * m^3 ≤ 100 * m^4 := sixty_le_hundred m hm1
  have hn' : n + 4*m*t ≤ n + 60*m^3 := hn
  have hv' : v + 6*m*t ≤ v + 60*m^3 := hv
  have hcast : ((A+100:ℕ):ℝ) = (A:ℝ) + 100 := by push_cast; ring
  have N1 : n + 4*m*t ≤ (A+100)*m^4 := by
    rw [add_mul]
    nlinarith [hn', hnA, h60]
  have N2 : v + 6*m*t ≤ (A+100)*m^4 := by
    rw [add_mul]
    nlinarith [hv', hvA, h60]
  have N3 : b ≤ (A+100)*m^8 := by
    rw [add_mul]
    nlinarith [hbA, Nat.zero_le (m^8)]
  have hpin' : (m:ℝ)^20 ≤ ((A+100:ℕ):ℝ) * Real.log (d.val : ℝ) := by
    rw [hcast, add_mul]
    nlinarith [hpin, mul_nonneg (by norm_num : (0:ℝ) ≤ 100) hlog]
  exact ⟨⟨by omega, hm, le_trans hn1 (Nat.le_add_right n (4*m*t)), hpin', N1, N3⟩,
    le_trans hv1 (Nat.le_add_right v (6*m*t)), N2, hr⟩

end Parisi.OddIteration.Proofs
