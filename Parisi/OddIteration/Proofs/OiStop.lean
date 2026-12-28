module
public import Parisi.OddIteration.Statements.Control

namespace Parisi.OddIteration.Proofs

private lemma dim_one_le (d : ℕ+) : (1:ℝ) ≤ ((d:ℕ):ℝ) := by
  have h : 1 ≤ (d:ℕ) := d.pos
  exact_mod_cast h

private lemma rpow_neg_nat (D : ℝ) (hD : 0 < D) (m : ℕ) :
    D ^ (-(m:ℝ)) = (1/D) ^ m := by
  rw [Real.rpow_neg hD.le, Real.rpow_natCast, one_div, inv_pow]

private lemma pow4_eq (D : ℝ) (hD : 0 < D) :
    (D ^ ((-3:ℝ)/8)) ^ 4 = (1/D) * D ^ ((-1:ℝ)/2) := by
  have h1 : D ^ ((-3:ℝ)/8 * 4) = (D ^ ((-3:ℝ)/8)) ^ 4 := by
    rw [Real.rpow_mul hD.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h2 : (-3:ℝ)/8 * 4 = -1 + (-1:ℝ)/2 := by norm_num
  rw [← h1, h2, Real.rpow_add hD, Real.rpow_neg_one, one_div]

private lemma real_core (D e x y : ℝ) (m h j : ℕ) (hD0 : 0 < D) (hD1 : 1 ≤ D) (hm : 4 ≤ m)
    (hx1 : 1/D ≤ x) (hx2 : x ≤ e) (hx_le1 : x ≤ 1) (hy : 2*e ≤ y) (hy1 : y ≤ 1)
    (hy4 : y^4 = (1/D) * x) (hh : h = 2*m ∨ j = 4*m) :
    (1/D)^h * (2*e)^j ≤ e * (1/D)^m := by
  have hu0 : 0 ≤ 1/D := div_nonneg zero_le_one hD0.le
  have hu1 : 1/D ≤ 1 := by
    rw [div_le_iff₀ hD0]
    linarith
  have hx0 : 0 ≤ x := le_trans hu0 hx1
  have he0 : 0 ≤ e := le_trans hx0 hx2
  have h2e0 : 0 ≤ 2*e := by linarith
  have h2e1 : 2*e ≤ 1 := le_trans hy hy1
  rcases hh with hh | hh
  · subst hh
    have hA : (1/D)^m ≤ e :=
      le_trans (pow_le_of_le_one hu0 hu1 (by omega)) (le_trans hx1 hx2)
    have hB : (2*e)^j ≤ 1 := pow_le_one₀ h2e0 h2e1
    have hC : 0 ≤ (1/D)^m := pow_nonneg hu0 m
    calc (1/D)^(2*m) * (2*e)^j ≤ (1/D)^(2*m) := mul_le_of_le_one_right (pow_nonneg hu0 _) hB
      _ = (1/D)^m * (1/D)^m := by rw [two_mul, pow_add]
      _ ≤ e * (1/D)^m := mul_le_mul_of_nonneg_right hA hC
  · subst hh
    have hh1 : (1/D)^h ≤ 1 := pow_le_one₀ hu0 hu1
    calc (1/D)^h * (2*e)^(4*m) ≤ 1 * (2*e)^(4*m) :=
          mul_le_mul_of_nonneg_right hh1 (pow_nonneg h2e0 _)
      _ = (2*e)^(4*m) := one_mul _
      _ = ((2*e)^4)^m := by rw [pow_mul]
      _ ≤ ((y)^4)^m := pow_le_pow_left₀ (pow_nonneg h2e0 4) (pow_le_pow_left₀ h2e0 hy 4) m
      _ = ((1/D) * x)^m := by rw [hy4]
      _ = (1/D)^m * x^m := mul_pow _ _ _
      _ ≤ (1/D)^m * x :=
          mul_le_mul_of_nonneg_left (pow_le_of_le_one hx0 hx_le1 (by omega)) (pow_nonneg hu0 m)
      _ ≤ (1/D)^m * e := mul_le_mul_of_nonneg_left hx2 (pow_nonneg hu0 m)
      _ = e * (1/D)^m := mul_comm _ _

public theorem OiStop : Parisi.oiStopStatement := by
  unfold Parisi.oiStopStatement
  intro d hd m h j hm hh
  unfold Parisi.oiScalars at hd
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hd
  have hD1 : (1:ℝ) ≤ ((d:ℕ):ℝ) := dim_one_le d
  have hD0 : (0:ℝ) < ((d:ℕ):ℝ) := by linarith
  have hx_le1 : Real.rpow ((d:ℕ):ℝ) ((-1:ℝ)/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  have hp : Real.rpow ((d:ℕ):ℝ) (-(m:ℝ)) = (1/((d:ℕ):ℝ))^m :=
    rpow_neg_nat _ hD0 m
  have key := real_core ((d:ℕ):ℝ) (Parisi.Spatial.eta d) (Real.rpow ((d:ℕ):ℝ) ((-1:ℝ)/2))
    (Real.rpow ((d:ℕ):ℝ) ((-3:ℝ)/8)) m h j hD0 hD1 hm hs1 hs2 hx_le1 hs3 hs4
    (pow4_eq _ hD0) hh
  unfold Parisi.oiDiscount
  rw [hp]
  exact key

end Parisi.OddIteration.Proofs
