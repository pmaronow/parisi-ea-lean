module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

private lemma crsr_cube_ge {m : ℕ} (hm : 4 ≤ m) : 64 ≤ m ^ 3 := by
  have h : 4 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
  simpa using h

private lemma crsr_four_mul_le {m : ℕ} (hm : 4 ≤ m) : 4 * m ≤ m ^ 4 := by
  calc 4 * m ≤ 64 * m := Nat.mul_le_mul (by norm_num) (le_refl m)
    _ ≤ m ^ 3 * m := Nat.mul_le_mul (crsr_cube_ge hm) (le_refl m)
    _ = m ^ 4 := by ring

private lemma crsr_six_mul_le {m : ℕ} (hm : 4 ≤ m) : 6 * m + 1 ≤ m ^ 4 := by
  calc 6 * m + 1 ≤ 64 * m := by omega
    _ ≤ m ^ 3 * m := Nat.mul_le_mul (crsr_cube_ge hm) (le_refl m)
    _ = m ^ 4 := by ring

private lemma crsr_log_dim_nonneg (d : Parisi.Dim) : 0 ≤ Real.log (d.val : ℝ) := by
  have h1 : 1 ≤ d.val := d.pos
  have h2 : (1 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h1
  exact Real.log_nonneg h2

private lemma crsr_log_shift (R A m : ℕ) (hm : 4 ≤ m)
    (h : Real.log (2 + (R : ℝ)) ≤ (A : ℝ) * (m : ℝ) ^ 3) :
    Real.log (2 + ((R + 1 : ℕ) : ℝ)) ≤ ((A + 1 : ℕ) : ℝ) * (m : ℝ) ^ 3 := by
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hpos : (0 : ℝ) < 2 + (R : ℝ) := by linarith
  have hpos' : (0 : ℝ) < 2 + ((R + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hle : 2 + ((R + 1 : ℕ) : ℝ) ≤ 2 * (2 + (R : ℝ)) := by
    push_cast; linarith
  have hlog : Real.log (2 + ((R + 1 : ℕ) : ℝ)) ≤ Real.log (2 * (2 + (R : ℝ))) :=
    Real.log_le_log hpos' hle
  have hmul : Real.log (2 * (2 + (R : ℝ))) = Real.log 2 + Real.log (2 + (R : ℝ)) :=
    Real.log_mul (by norm_num) hpos.ne'
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have hA1 : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
  rw [hA1]
  nlinarith

private lemma crsr_unpack {d : Parisi.Dim} {A m b n v R : ℕ}
    (h : Parisi.Spatial.extended d A m b n v R) :
    1 ≤ A ∧ 4 ≤ m ∧ 1 ≤ n ∧ (m : ℝ) ^ 20 ≤ (A : ℝ) * Real.log d.val ∧
      n ≤ A * m ^ 4 ∧ b ≤ A * m ^ 8 ∧ 1 ≤ v ∧ v ≤ A * m ^ 4 ∧
      Real.log (2 + (R : ℝ)) ≤ (A : ℝ) * (m : ℝ) ^ 3 := by
  unfold Parisi.Spatial.extended Parisi.Spatial.regime at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma crsr_mk {d : Parisi.Dim} {A m b n v R : ℕ} (hA : 1 ≤ A) (hm : 4 ≤ m)
    (hn : 1 ≤ n) (hlog : (m : ℝ) ^ 20 ≤ (A : ℝ) * Real.log d.val) (hnA : n ≤ A * m ^ 4)
    (hbA : b ≤ A * m ^ 8) (hv1 : 1 ≤ v) (hvA : v ≤ A * m ^ 4)
    (hR : Real.log (2 + (R : ℝ)) ≤ (A : ℝ) * (m : ℝ) ^ 3) :
    Parisi.Spatial.extended d A m b n v R := by
  unfold Parisi.Spatial.extended Parisi.Spatial.regime
  exact ⟨⟨hA, hm, hn, hlog, hnA, hbA⟩, hv1, hvA, hR⟩

public theorem CRStepRegime : Parisi.CRStepRegimeStatement := by
  intro d A m b n v R h
  obtain ⟨hA, hm, hn, hlog, hnA, hbA, hv1, hvA, hR⟩ := crsr_unpack h
  have hd : (0 : ℝ) ≤ Real.log (d.val : ℝ) := crsr_log_dim_nonneg d
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hlogA : (m : ℝ) ^ 20 ≤ ((A + 1 : ℕ) : ℝ) * Real.log d.val := by
    push_cast
    nlinarith
  have hnA' : n ≤ (A + 1) * m ^ 4 := by
    have := crsr_four_mul_le hm
    nlinarith
  have hbA' : b ≤ (A + 1) * m ^ 8 := by
    nlinarith [Nat.zero_le (m ^ 8)]
  have hvA' : v ≤ (A + 1) * m ^ 4 := by
    nlinarith [Nat.zero_le (m ^ 4)]
  have hR' : Real.log (2 + (R : ℝ)) ≤ ((A + 1 : ℕ) : ℝ) * (m : ℝ) ^ 3 := by
    push_cast
    nlinarith
  have hn4 : n + 4 * m ≤ (A + 1) * m ^ 4 := by
    have := crsr_four_mul_le hm
    nlinarith
  have hv6 : v + 6 * m + 1 ≤ (A + 1) * m ^ 4 := by
    have := crsr_six_mul_le hm
    nlinarith
  have hR1 := crsr_log_shift R A m hm hR
  refine ⟨crsr_mk (by omega) hm hn hlogA hnA' hbA' hv1 hvA' hR', ?_⟩
  exact crsr_mk (by omega) hm (by omega) hlogA hn4 hbA' (by omega) hv6 hR1

end Parisi.ComparisonRecursion.Proofs
