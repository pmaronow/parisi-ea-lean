module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

open Filter

private lemma ppRange_log_tendsto :
    Tendsto (fun d : Parisi.Dim => Real.log ((d.val : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

private lemma ppRange_alg (A m b v : ℕ) (l : ℝ) (hA : 1 ≤ A) (hm : 1 ≤ m)
    (hl : 256 * (A:ℝ)^2 ≤ l) (hreg : (m:ℝ)^20 ≤ (A:ℝ) * l)
    (hv : v ≤ A * m^4) (hb : b ≤ A * m^8) :
    (m:ℝ)^6 ≤ l ∧ ((v+b:ℕ):ℝ) ≤ 2 * (A:ℝ)^2 * l := by
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hA2 : (A:ℝ) ≤ (A:ℝ)^2 := by nlinarith
  have hAl : (A:ℝ) ≤ l := by nlinarith [sq_nonneg (A:ℝ)]
  have hl1 : (1:ℝ) ≤ l := by nlinarith
  have hl0 : (0:ℝ) ≤ l := by linarith
  have hA3 : (A:ℝ) * l ≤ l^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hAl hl0]
  have hm18 : (m:ℝ)^18 ≤ l^3 :=
    le_trans (pow_le_pow_right₀ hmr (by norm_num : 18 ≤ 20)) (le_trans hreg hA3)
  have hm6 : (m:ℝ)^6 ≤ l := by
    have e : ((m:ℝ)^6)^3 = (m:ℝ)^18 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) hl0 (by norm_num : (3:ℕ) ≠ 0)).mp
      (by rw [e]; exact hm18)
  have hvb : ((v+b:ℕ):ℝ) ≤ 2 * (A:ℝ)^2 * l := by
    have hv' : (v:ℝ) ≤ (A:ℝ) * (m:ℝ)^4 := by exact_mod_cast hv
    have hb' : (b:ℝ) ≤ (A:ℝ) * (m:ℝ)^8 := by exact_mod_cast hb
    have hm48 : (m:ℝ)^4 ≤ (m:ℝ)^8 := pow_le_pow_right₀ hmr (by norm_num)
    have hm8 : (m:ℝ)^8 ≤ (A:ℝ) * l :=
      le_trans (pow_le_pow_right₀ hmr (by norm_num : 8 ≤ 20)) hreg
    have h1 : (A:ℝ) * (m:ℝ)^4 ≤ (A:ℝ) * (m:ℝ)^8 :=
      mul_le_mul_of_nonneg_left hm48 (by linarith)
    have h2 : (A:ℝ) * (m:ℝ)^8 ≤ (A:ℝ) * ((A:ℝ) * l) :=
      mul_le_mul_of_nonneg_left hm8 (by linarith)
    push_cast
    nlinarith [h1, h2, hv', hb']
  exact ⟨hm6, hvb⟩

private lemma ppRange_exp_bound (A : ℕ) (l : ℝ) (hl : 256 * (A:ℝ)^2 ≤ l) :
    2 * (A:ℝ)^2 * l ≤ Real.exp (l/8) := by
  have h0 : 0 ≤ l := by nlinarith [sq_nonneg (A:ℝ)]
  have h1 : 2 * (A:ℝ)^2 * l ≤ l^2/128 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hl)]
  have h2 := Real.pow_div_factorial_le_exp (x := l/8) (by linarith) 2
  norm_num [Nat.factorial] at h2
  linarith

public theorem ppRange : Parisi.ppRangeStatement := by
  unfold Parisi.ppRangeStatement
  intro A hA
  filter_upwards [ppRange_log_tendsto.eventually_ge_atTop (max 4 (256 * (A:ℝ)^2))] with d hd
  have hl : 256 * (A:ℝ)^2 ≤ Real.log ((d.val:ℕ):ℝ) := le_trans (le_max_right _ _) hd
  have hdpos : (0:ℝ) < ((d.val:ℕ):ℝ) := by exact_mod_cast d.pos
  have hpow : ((d.val:ℕ):ℝ) ^ (1/8:ℝ) = Real.exp (Real.log ((d.val:ℕ):ℝ) / 8) := by
    rw [Real.rpow_def_of_pos hdpos]
    congr 1
    ring
  intro m b n v R hext
  unfold Parisi.Spatial.extended Parisi.Spatial.regime at hext
  obtain ⟨⟨hA', hm4, _, hreg, _, hbm⟩, _, hvm, _⟩ := hext
  obtain ⟨hmsq, hvb⟩ := ppRange_alg A m b v _ hA' (by omega) hl hreg hvm hbm
  have hlpow : (m:ℝ) ≤ Real.log ((d.val:ℕ):ℝ) ^ (1/6:ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity)
      (by linarith [sq_nonneg (A:ℝ)]) (by norm_num)]
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact hmsq
  refine ⟨?_, ?_⟩
  · unfold Parisi.Spatial.momentRange
    exact ⟨hm4, hlpow⟩
  · change ((v+b:ℕ):ℝ) ≤ ((d.val:ℕ):ℝ) ^ (1/8:ℝ)
    rw [hpow]
    exact le_trans hvb (ppRange_exp_bound A _ hl)

end Parisi.PinnedPairing.Proofs
