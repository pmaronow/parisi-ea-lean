module
public import Parisi.PinnedPairing.Statements.Summation

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

private lemma pp_m6_le_of_regime (d : Dim) (A m b n : ℕ) (h : regime d A m b n) :
    (m:ℝ)^6 ≤ (A:ℝ) * Real.log (d.val : ℝ) := by
  obtain ⟨_, hm, _, h20, _, _⟩ := h
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h6 : (m:ℝ)^6 ≤ (m:ℝ)^20 := pow_le_pow_right₀ hm1 (by norm_num)
  exact h6.trans h20

private lemma pp_two_exp_le (E : ℝ) (hE : 0 ≤ E) (m A : ℕ) (L : ℝ)
    (hm4 : (4:ℝ) ≤ (m:ℝ)) (hL : (m:ℝ)^6 ≤ (A:ℝ) * L) :
    2 * Real.exp (E * (m:ℝ)^5) ≤ Real.exp (L * ((A:ℝ) * (E+1) / (m:ℝ))) := by
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith
  have h5 : (1:ℝ) ≤ (m:ℝ)^5 := one_le_pow₀ (by linarith)
  have h2 : (2:ℝ) ≤ Real.exp ((m:ℝ)^5) := by
    have := Real.add_one_le_exp ((m:ℝ)^5)
    linarith
  have hE1 : 0 ≤ E + 1 := by linarith
  have hsum : (E+1) * (m:ℝ)^5 ≤ L * ((A:ℝ) * (E+1) / (m:ℝ)) := by
    have e1 : L * ((A:ℝ) * (E+1) / (m:ℝ)) = (E+1) * ((A:ℝ) * L) / (m:ℝ) := by ring
    rw [e1, le_div_iff₀ hm0]
    have e2 : (E+1) * (m:ℝ)^5 * (m:ℝ) = (E+1) * (m:ℝ)^6 := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hL hE1
  calc 2 * Real.exp (E * (m:ℝ)^5)
      ≤ Real.exp ((m:ℝ)^5) * Real.exp (E * (m:ℝ)^5) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((E+1) * (m:ℝ)^5) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (L * ((A:ℝ) * (E+1) / (m:ℝ))) := Real.exp_le_exp.mpr hsum

public theorem ppAbsorb : Parisi.ppAbsorbStatement := by
  intro d A m b n E D X hreg hE hX
  have hdpos : 0 < (d.val : ℕ) := d.pos
  have hd : (0:ℝ) < (d.val : ℝ) := by exact_mod_cast hdpos
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hreg.2.1
  have hm6 := pp_m6_le_of_regime d A m b n hreg
  have hkey := pp_two_exp_le E hE m A (Real.log (d.val : ℝ)) hm4 hm6
  have hb : ∀ C : ℝ, Parisi.Spatial.budget d C m
      = Real.exp (Real.log (d.val : ℝ) * (C / (m:ℝ))) := by
    intro C
    unfold Parisi.Spatial.budget
    exact Real.rpow_def_of_pos hd _
  unfold Parisi.ppLoss Parisi.ppTotal
  simp only [hb]
  have hsplit : Real.exp (Real.log (d.val : ℝ) * ((1 + D + (A:ℝ) * (E+1)) / (m:ℝ)))
      = Real.exp (Real.log (d.val : ℝ) * (1 / (m:ℝ))) *
        Real.exp (Real.log (d.val : ℝ) * (D / (m:ℝ))) *
        Real.exp (Real.log (d.val : ℝ) * ((A:ℝ) * (E+1) / (m:ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hpos : 0 ≤ Real.exp (Real.log (d.val : ℝ) * (1 / (m:ℝ))) *
      Real.exp (Real.log (d.val : ℝ) * (D / (m:ℝ))) := by positivity
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hpos) hX
  linarith [h3]

end Parisi.PinnedPairing.Proofs
