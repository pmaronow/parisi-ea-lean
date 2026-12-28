module
public import Parisi.StarGeometry.Statements.Rates

namespace Parisi.StarGeometry.Proofs

private lemma cube_rpow_le {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hbD : b ≤ D ^ (9/20:ℝ)) : b ^ 3 ≤ D ^ (27/20:ℝ) := by
  have h := pow_le_pow_left₀ hb hbD 3
  have e : (27/20:ℝ) = (9/20:ℝ) * ((3:ℕ):ℝ) := by norm_num
  rw [e, Real.rpow_mul_natCast hD]
  exact h

private lemma sq_rpow_le {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hbD : b ≤ D ^ (9/20:ℝ)) : b ^ 2 ≤ D ^ (9/10:ℝ) := by
  have h := pow_le_pow_left₀ hb hbD 2
  have e : (9/10:ℝ) = (9/20:ℝ) * ((2:ℕ):ℝ) := by norm_num
  rw [e, Real.rpow_mul_natCast hD]
  exact h

private lemma rpow_mul_self_eq {D : ℝ} (hD : 0 < D) (y : ℝ) :
    D ^ y * D = D ^ (y + 1) :=
  (Real.rpow_add_one hD.ne' y).symm

private lemma bsq_mul_le {D b : ℝ} (hD : 0 < D) (hb : 0 ≤ b)
    (hbD : b ≤ D ^ (9/20:ℝ)) : b ^ 2 * D ≤ D ^ (19/10:ℝ) := by
  have h2 := sq_rpow_le hD.le hb hbD
  have h3 : D ^ (9/10:ℝ) * D = D ^ (19/10:ℝ) := by
    rw [rpow_mul_self_eq hD]
    norm_num
  calc b ^ 2 * D ≤ D ^ (9/10:ℝ) * D := mul_le_mul_of_nonneg_right h2 hD.le
    _ = D ^ (19/10:ℝ) := h3

private lemma t_mul_le {D t : ℝ} (hD : 1 ≤ D) (htD : t ≤ Real.sqrt D) :
    t * D ≤ D ^ (19/10:ℝ) := by
  have hD0 : 0 < D := by linarith
  have hs : Real.sqrt D = D ^ (1/2:ℝ) := Real.sqrt_eq_rpow D
  rw [hs] at htD
  have h1 : t * D ≤ D ^ (1/2:ℝ) * D := mul_le_mul_of_nonneg_right htD hD0.le
  have h2 : D ^ (1/2:ℝ) * D = D ^ (3/2:ℝ) := by
    rw [rpow_mul_self_eq hD0]
    norm_num
  have h3 : D ^ (3/2:ℝ) ≤ D ^ (19/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  linarith

public theorem sgPowerCost : Parisi.sgPowerCostStatement := by
  unfold Parisi.sgPowerCostStatement
  intro D hD
  have hD0 : 0 < D := by linarith
  have hA : D ^ (9/20:ℝ) ≤ Real.sqrt D := by
    rw [Real.sqrt_eq_rpow D]
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  refine ⟨hA, ?_⟩
  intro b t hb ht hbD htD
  have hc := cube_rpow_le hD0.le hb hbD
  have hc' : D ^ (27/20:ℝ) ≤ D ^ (19/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have h1 : b ^ 3 ≤ D ^ (19/10:ℝ) := hc.trans hc'
  have h2 := bsq_mul_le hD0 hb hbD
  have h3 := t_mul_le hD htD
  have e : (b ^ 2 + t) * D = b ^ 2 * D + t * D := by ring
  show b ^ 3 + (b ^ 2 + t) * D ≤ 3 * D ^ (19/10:ℝ)
  rw [e]
  linarith

end Parisi.StarGeometry.Proofs
