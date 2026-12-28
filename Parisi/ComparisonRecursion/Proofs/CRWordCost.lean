module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

open Parisi

private theorem cr_word_m4 (m : ℕ) (hm : 4 ≤ m) :
    (1:ℝ) ≤ (m:ℝ)^4 ∧ 4*(m:ℝ)+1 ≤ (m:ℝ)^4 := by
  have h4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 : (0:ℝ) ≤ (m:ℝ) := by linarith
  have h2 : (16:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have h3 : (64:ℝ) ≤ (m:ℝ)^3 := by nlinarith
  have h43 : (m:ℝ) * 64 ≤ (m:ℝ) * (m:ℝ)^3 := mul_le_mul_of_nonneg_left h3 h0
  constructor
  · nlinarith
  · nlinarith

private theorem cr_word_log (p : Parameters) (A : ℕ) (K : ℝ) (m : ℕ) (x : ℝ)
    (hK : 64*(1+p.t)+4*((A:ℝ)+6) ≤ K) (hm : 4 ≤ m)
    (hxl : 1 ≤ x) (hxu : x ≤ ((A:ℝ)+6)*(m:ℝ)^4) :
    Real.log (32*(1+p.t)*x^2) ≤ K*(m:ℝ)^4/2 := by
  have hpow := cr_word_m4 m hm
  have hm4 : (1:ℝ) ≤ (m:ℝ)^4 := hpow.1
  have hA : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
  have hpt : (0:ℝ) < 1 + p.t := by linarith [p.ht]
  have hc : (0:ℝ) < 32*(1+p.t) := by linarith
  have hx0 : (0:ℝ) < x := by linarith
  have hx2 : (0:ℝ) < x^2 := pow_pos hx0 2
  rw [Real.log_mul hc.ne' hx2.ne', Real.log_pow]
  have a1 : Real.log (32*(1+p.t)) ≤ 32*(1+p.t) := Real.log_le_self hc.le
  have a2 : Real.log x ≤ x := Real.log_le_self hx0.le
  have h5 : 0 ≤ (K/2 - 2*((A:ℝ)+6) - 32*(1+p.t)) * (m:ℝ)^4 :=
    mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ (1+p.t)*((m:ℝ)^4 - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have key : 32*(1+p.t) + 2*((A:ℝ)+6)*(m:ℝ)^4 ≤ K*(m:ℝ)^4/2 := by
    nlinarith [h5, h7]
  push_cast
  nlinarith [a1, a2, hxu, key]

public theorem CRWordCost : Parisi.CRWordCostStatement := by
  unfold Parisi.CRWordCostStatement
  intro p A K m n hK hm hn
  have hK' : 64*(1+p.t)+4*((A:ℝ)+6) ≤ K := hK
  have hpow := cr_word_m4 m hm
  have hm4 : (1:ℝ) ≤ (m:ℝ)^4 := hpow.1
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have hA : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
  have hn' : (n:ℝ) ≤ ((A:ℝ)+1)*(m:ℝ)^4 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at h
    exact h
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n:ℝ)+4*(m:ℝ)+1 := ⟨_, rfl⟩
  have hMeq : crM p n m = 32*(1+p.t)*x^2 := by
    unfold crM
    rw [hx]
  rw [hMeq, ← hx]
  have hxl : 1 ≤ x := by rw [hx]; linarith
  have hxu : x ≤ ((A:ℝ)+6)*(m:ℝ)^4 := by
    rw [hx]
    nlinarith [hn', hpow.2, mul_nonneg hA (by positivity : (0:ℝ) ≤ (m:ℝ)^4)]
  have hc1 : (1:ℝ) ≤ 32*(1+p.t) := by linarith [p.ht]
  have hx2 : 1 ≤ x^2 := by nlinarith
  have hM1 : 1 ≤ 32*(1+p.t)*x^2 := by nlinarith
  refine ⟨?_, ?_⟩
  · have hMpos : 0 < 32*(1+p.t)*x^2 := by linarith
    have hlog := cr_word_log p A K m x hK' hm hxl hxu
    have hle : 32*(1+p.t)*x^2 ≤ Real.exp (K*(m:ℝ)^4/2) :=
      (Real.log_le_iff_le_exp hMpos).mp hlog
    have hpowle : (32*(1+p.t)*x^2)^(2*m) ≤ (Real.exp (K*(m:ℝ)^4/2))^(2*m) :=
      pow_le_pow_left₀ hMpos.le hle _
    have hexp : (Real.exp (K*(m:ℝ)^4/2))^(2*m) = Real.exp (K*(m:ℝ)^5) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp] at hpowle
    exact hpowle
  · have h1 : x^2 ≤ 32*(1+p.t)*x^2 := le_mul_of_one_le_left (sq_nonneg x) hc1
    have h2 : 32*(1+p.t)*x^2 ≤ (32*(1+p.t)*x^2)^(2*m) :=
      le_self_pow₀ hM1 (by omega)
    exact h1.trans h2

end Parisi.ComparisonRecursion.Proofs
