module
public import Parisi.TaylorExpansion.Statements.Conclusion

namespace Parisi.TaylorExpansion.Proofs

private theorem one_le_dim_real (d : Parisi.Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  have h0 : 0 < d.val := d.pos
  exact_mod_cast h0

private theorem budget_mono_exp (d : Parisi.Dim) (m : ℕ) {C J : ℝ} (h : C ≤ J) :
    Parisi.Spatial.budget d C m ≤ Parisi.Spatial.budget d J m := by
  unfold Parisi.Spatial.budget
  apply Real.rpow_le_rpow_of_exponent_le (one_le_dim_real d)
  gcongr

private theorem eta_nonneg_dim (d : Parisi.Dim) : 0 ≤ Parisi.Spatial.eta d := by
  unfold Parisi.Spatial.eta
  have h1 : (1 : ℝ) ≤ (d.val : ℝ) := one_le_dim_real d
  apply mul_nonneg
  · exact Real.rpow_nonneg (by linarith) _
  · apply pow_nonneg
    exact Real.log_nonneg h1

private theorem hMoment_nonneg_dim (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (i : _) (m : ℕ) : 0 ≤ Parisi.Spatial.hMoment p d L i m := by
  unfold Parisi.Spatial.hMoment
  have h1 : (0 : ℝ) ≤ (d.val : ℝ) := by linarith [one_le_dim_real d]
  exact add_nonneg (Real.rpow_nonneg h1 _) (Real.sqrt_nonneg _)

public theorem TayPinChange : Parisi.TayPinChangeStatement := by
  unfold Parisi.TayPinChangeStatement
  intro p d L D H J a i m hDJ hHJ ha hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hD : Parisi.Spatial.budget d D m ≤ Parisi.Spatial.budget d J m :=
    budget_mono_exp d m hDJ
  have hH : a ≤ Parisi.Spatial.budget d J m :=
    ha.trans (budget_mono_exp d m hHJ)
  have hE : 0 ≤ Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m :=
    mul_nonneg (eta_nonneg_dim d) (hMoment_nonneg_dim p d L i m)
  have hS : 0 ≤ Real.sqrt (Parisi.Spatial.rho d L) := Real.sqrt_nonneg _
  have h1 : Parisi.Spatial.budget d D m * (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m)
      ≤ Parisi.Spatial.budget d J m * (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m) :=
    mul_le_mul_of_nonneg_right hD hE
  have h2 : a * Real.sqrt (Parisi.Spatial.rho d L)
      ≤ Parisi.Spatial.budget d J m * Real.sqrt (Parisi.Spatial.rho d L) :=
    mul_le_mul_of_nonneg_right hH hS
  calc Parisi.Spatial.budget d D m * Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m
        + a * Real.sqrt (Parisi.Spatial.rho d L)
      = Parisi.Spatial.budget d D m * (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m)
        + a * Real.sqrt (Parisi.Spatial.rho d L) := by ring
    _ ≤ Parisi.Spatial.budget d J m * (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m)
        + Parisi.Spatial.budget d J m * Real.sqrt (Parisi.Spatial.rho d L) :=
          add_le_add h1 h2
    _ = Parisi.Spatial.budget d J m *
        (Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m + Real.sqrt (Parisi.Spatial.rho d L)) := by
          ring

end Parisi.TaylorExpansion.Proofs
