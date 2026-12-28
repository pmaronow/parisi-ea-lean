module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

open Parisi

private lemma floor_bounds (p : Parameters) (A : ℕ) (K : ℝ) (h : crFloor p A ≤ K) :
    2 * ((A:ℝ) + 1) ≤ K ∧ 2 ≤ K := by
  have ht : 0 < p.t := p.ht
  have hA : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
  unfold crFloor at h
  constructor <;> linarith

private lemma one_le_real (m : ℕ) (hm : 4 ≤ m) : (1:ℝ) ≤ (m:ℝ) := by
  exact_mod_cast (show 1 ≤ m by omega)

private lemma pow_five_bounds (x : ℝ) (hx : 1 ≤ x) :
    x^4 ≤ x^5 ∧ x ≤ x^5 := by
  have h0 : (0:ℝ) ≤ x := by linarith
  have h4 : (0:ℝ) ≤ x^4 := by positivity
  have h1 : 1 ≤ x^4 := one_le_pow₀ hx
  have h5 : x^5 = x * x^4 := by ring
  constructor
  · rw [h5]
    exact le_mul_of_one_le_left h4 hx
  · rw [h5]
    nlinarith

private lemma count_le (A : ℕ) (K : ℝ) (m v : ℕ) (hK : 2 * ((A:ℝ) + 1) ≤ K)
    (hm : 4 ≤ m) (hv : v ≤ (A+1)*m^4) : (v:ℝ) ≤ K * (m:ℝ)^5 := by
  have hx := one_le_real m hm
  obtain ⟨h4, _⟩ := pow_five_bounds (m:ℝ) hx
  have hvR : (v:ℝ) ≤ ((A:ℝ)+1) * (m:ℝ)^4 := by exact_mod_cast hv
  have hA0 : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
  have hK0 : 0 ≤ K := by linarith
  have hAK : (A:ℝ) + 1 ≤ K := by linarith
  have hp4 : (0:ℝ) ≤ (m:ℝ)^4 := by positivity
  calc (v:ℝ) ≤ ((A:ℝ)+1) * (m:ℝ)^4 := hvR
    _ ≤ K * (m:ℝ)^4 := mul_le_mul_of_nonneg_right hAK hp4
    _ ≤ K * (m:ℝ)^5 := mul_le_mul_of_nonneg_left h4 hK0

private lemma steps_le (K : ℝ) (m : ℕ) (hK2 : 2 ≤ K) (hm : 4 ≤ m) :
    2 * (m:ℝ) ≤ K * (m:ℝ)^5 := by
  have hx := one_le_real m hm
  obtain ⟨_, h1⟩ := pow_five_bounds (m:ℝ) hx
  have hm5 : (0:ℝ) ≤ (m:ℝ)^5 := by positivity
  have h2 : 2 * (m:ℝ)^5 ≤ K * (m:ℝ)^5 := mul_le_mul_of_nonneg_right hK2 hm5
  linarith

private lemma radius_le (A : ℕ) (K : ℝ) (m R : ℕ) (hK : 2 * ((A:ℝ) + 1) ≤ K)
    (hm : 4 ≤ m) (hR : Real.log (2 + (R:ℝ)) ≤ ((A:ℝ)+1) * (m:ℝ)^3) :
    2 * (m:ℝ) * Real.log (2 + (R:ℝ)) ≤ K * (m:ℝ)^5 := by
  have hx := one_le_real m hm
  obtain ⟨h4, _⟩ := pow_five_bounds (m:ℝ) hx
  have hm0 : (0:ℝ) ≤ 2 * (m:ℝ) := by positivity
  have hA0 : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
  have hK0 : 0 ≤ K := by linarith
  have hp4 : (0:ℝ) ≤ (m:ℝ)^4 := by positivity
  have h1 : 2 * (m:ℝ) * Real.log (2 + (R:ℝ))
      ≤ 2 * (m:ℝ) * (((A:ℝ)+1) * (m:ℝ)^3) :=
    mul_le_mul_of_nonneg_left hR hm0
  have h2 : 2 * (m:ℝ) * (((A:ℝ)+1) * (m:ℝ)^3)
      = (2 * ((A:ℝ)+1)) * (m:ℝ)^4 := by ring
  have h3 : (2 * ((A:ℝ)+1)) * (m:ℝ)^4 ≤ K * (m:ℝ)^4 :=
    mul_le_mul_of_nonneg_right hK hp4
  have h5 : K * (m:ℝ)^4 ≤ K * (m:ℝ)^5 := mul_le_mul_of_nonneg_left h4 hK0
  linarith

public theorem CRSize : Parisi.CRSizeStatement := by
  intro p A K m v R hK hm hv hR
  dsimp only
  obtain ⟨hAK, hK2⟩ := floor_bounds p A K hK
  have hE := Real.add_one_le_exp (K * (m:ℝ)^5)
  have hv' := count_le A K m v hAK hm hv
  have hs := steps_le K m hK2 hm
  refine ⟨by linarith, by linarith, ?_⟩
  have hpos : (0:ℝ) < (2 + (R:ℝ))^(2*m) := by positivity
  rw [← Real.log_le_iff_le_exp hpos, Real.log_pow]
  push_cast
  exact radius_le A K m R hAK hm hR

end Parisi.ComparisonRecursion.Proofs
