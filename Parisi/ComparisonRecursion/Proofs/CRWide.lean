module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

private lemma log_dim_nonneg (d : Parisi.Dim) : (0:ℝ) ≤ Real.log (d.val : ℝ) := by
  apply Real.log_nonneg
  have h : (1:ℕ) ≤ d.val := d.pos
  exact_mod_cast h

private lemma extended_mono {d : Parisi.Dim} {A B m b n v R : ℕ} (hAB : A ≤ B)
    (h : Parisi.Spatial.extended d A m b n v R) :
    Parisi.Spatial.extended d B m b n v R := by
  unfold Parisi.Spatial.extended Parisi.Spatial.regime at h ⊢
  obtain ⟨⟨hA, hm, hn, hm20, hn4, hb8⟩, hv1, hv4, hR⟩ := h
  have hAB' : (A:ℝ) ≤ (B:ℝ) := by exact_mod_cast hAB
  have hlog := log_dim_nonneg d
  have hm3 : (0:ℝ) ≤ (m:ℝ)^3 := by positivity
  refine ⟨⟨by omega, hm, hn, ?_, Nat.le_trans hn4 (Nat.mul_le_mul hAB (le_refl _)),
    Nat.le_trans hb8 (Nat.mul_le_mul hAB (le_refl _))⟩,
    hv1, Nat.le_trans hv4 (Nat.mul_le_mul hAB (le_refl _)), ?_⟩
  · exact le_trans hm20 (mul_le_mul_of_nonneg_right hAB' hlog)
  · exact le_trans hR (mul_le_mul_of_nonneg_right hAB' hm3)

private lemma growRadius_le (c m R : ℕ) :
    (2 + ((Parisi.Spatial.growRadius c m R : ℕ) : ℝ)) ≤
      3 * Real.exp ((c:ℝ) * (m:ℝ)^2) * (2 + (R:ℝ)) := by
  unfold Parisi.Spatial.growRadius
  push_cast
  have he1 : (1:ℝ) ≤ Real.exp ((c:ℝ) * (m:ℝ)^2) :=
    Real.one_le_exp (by positivity)
  have hX : ((⌈Real.exp ((c:ℝ) * (m:ℝ)^2)⌉₊ : ℕ) : ℝ) < Real.exp ((c:ℝ) * (m:ℝ)^2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hX2 : ((⌈Real.exp ((c:ℝ) * (m:ℝ)^2)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp ((c:ℝ) * (m:ℝ)^2) := by
    linarith
  have hR0 : (0:ℝ) ≤ 2 + (R:ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hX2 hR0
  have h2 : (2:ℝ) ≤ Real.exp ((c:ℝ) * (m:ℝ)^2) * (2 + (R:ℝ)) := by nlinarith
  nlinarith

private lemma log_growRadius_le (c m R : ℕ) :
    Real.log (2 + ((Parisi.Spatial.growRadius c m R : ℕ) : ℝ)) ≤
      2 + (c:ℝ) * (m:ℝ)^2 + Real.log (2 + (R:ℝ)) := by
  have hpos : (0:ℝ) < 2 + ((Parisi.Spatial.growRadius c m R : ℕ) : ℝ) := by positivity
  have hmono := Real.log_le_log hpos (growRadius_le c m R)
  have hprod : Real.log (3 * Real.exp ((c:ℝ) * (m:ℝ)^2) * (2 + (R:ℝ))) =
      Real.log 3 + (c:ℝ) * (m:ℝ)^2 + Real.log (2 + (R:ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp]
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith
  linarith

private lemma log_wide_le (A c m R : ℕ) (hm : 4 ≤ m)
    (hR : Real.log (2 + (R:ℝ)) ≤ ((A+1:ℕ):ℝ) * (m:ℝ)^3) :
    Real.log (2 + ((Parisi.Spatial.growRadius c m R : ℕ) : ℝ)) ≤
      ((Parisi.crWide A c : ℕ) : ℝ) * (m:ℝ)^3 := by
  have h1 := log_growRadius_le c m R
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ (m:ℝ) - 4 := by linarith
  have hm1 : (0:ℝ) ≤ (m:ℝ) - 1 := by linarith
  have hm3 : (64:ℝ) ≤ (m:ℝ)^3 := by
    nlinarith [mul_nonneg (mul_nonneg hm0 hm0) hm0, mul_nonneg hm0 hm0]
  have hm2 : (m:ℝ)^2 ≤ (m:ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) hm1]
  have hc0 : (0:ℝ) ≤ (c:ℝ) := by positivity
  have hc1 : (c:ℝ) * (m:ℝ)^2 ≤ (c:ℝ) * (m:ℝ)^3 := mul_le_mul_of_nonneg_left hm2 hc0
  have hc2 : (0:ℝ) ≤ (c:ℝ) * (m:ℝ)^3 := by positivity
  unfold Parisi.crWide
  push_cast at hR ⊢
  nlinarith

private lemma cm3_le (c m : ℕ) (hm : 4 ≤ m) : c * m^3 ≤ 2 * (c+1) * m^4 := by
  have h1 : m^3 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : c * m^3 ≤ c * m^4 := Nat.mul_le_mul (le_refl _) h1
  have h3 : c * m^4 ≤ 2 * (c+1) * m^4 := by nlinarith [Nat.zero_le (m^4)]
  exact le_trans h2 h3

private lemma extended_grow (d : Parisi.Dim) (A c m b n v R : ℕ) (hc : 1 ≤ c)
    (h : Parisi.Spatial.extended d (A+1) m b n v R) :
    Parisi.Spatial.extended d (Parisi.crWide A c) m b
      (Parisi.Spatial.enlarge c m n) (Parisi.Spatial.enlarge c m v)
      (Parisi.Spatial.growRadius c m R) := by
  unfold Parisi.Spatial.extended Parisi.Spatial.regime at h ⊢
  unfold Parisi.Spatial.enlarge Parisi.Spatial.growRadius
  obtain ⟨⟨hA, hm, hn, hm20, hn4, hb8⟩, hv1, hv4, hR⟩ := h
  have hAB : A + 1 ≤ Parisi.crWide A c := by unfold Parisi.crWide; omega
  have hAB' : ((A+1:ℕ):ℝ) ≤ ((Parisi.crWide A c : ℕ) : ℝ) := by exact_mod_cast hAB
  have hlog := log_dim_nonneg d
  have hkey := cm3_le c m hm
  refine ⟨⟨by unfold Parisi.crWide; omega, hm, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Nat.le_trans hn (Nat.le_add_right _ _)
  · exact le_trans hm20 (mul_le_mul_of_nonneg_right hAB' hlog)
  · unfold Parisi.crWide
    nlinarith
  · exact Nat.le_trans hb8 (Nat.mul_le_mul hAB (le_refl _))
  · exact Nat.le_trans hv1 (Nat.le_add_right _ _)
  · unfold Parisi.crWide
    nlinarith
  · exact log_wide_le A c m R hm hR

public theorem CRWide : Parisi.CRWideStatement := by
  unfold Parisi.CRWideStatement
  intro d A c m b n v R hc h
  have hAB : A + 1 ≤ Parisi.crWide A c := by unfold Parisi.crWide; omega
  exact ⟨extended_mono hAB h, extended_grow d A c m b n v R hc h⟩

end Parisi.ComparisonRecursion.Proofs
