module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

private lemma oe_budget_nonneg (d : Parisi.Dim) (C : ℝ) (m : ℕ) :
    0 ≤ Parisi.Spatial.budget d C m := by
  unfold Parisi.Spatial.budget
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma oe_budget_mono (d : Parisi.Dim) (m : ℕ) {C D : ℝ} (h : C ≤ D) :
    Parisi.Spatial.budget d C m ≤ Parisi.Spatial.budget d D m := by
  unfold Parisi.Spatial.budget
  have hd1 : 1 ≤ d.val := d.pos
  have hd : (1:ℝ) ≤ (d.val : ℝ) := by exact_mod_cast hd1
  apply Real.rpow_le_rpow_of_exponent_le hd
  gcongr

public theorem oePinBound : Parisi.oePinBoundStatement := by
  intro d L p i m S T hS hT hF
  have hfl : Real.sqrt (Parisi.Spatial.rho d L) ≤
      Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m := hF p i
  have hB1 : Parisi.Spatial.budget d S m ≤ Parisi.Spatial.budget d (S + T) m :=
    oe_budget_mono d m (by linarith)
  have hB2 : Parisi.Spatial.budget d T m ≤ Parisi.Spatial.budget d (S + T) m :=
    oe_budget_mono d m (by linarith)
  have hB0 : 0 ≤ Parisi.Spatial.budget d (S + T) m := oe_budget_nonneg d (S + T) m
  have hs : 0 ≤ Real.sqrt (Parisi.Spatial.rho d L) := Real.sqrt_nonneg _
  have hx : 0 ≤ Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m := le_trans hs hfl
  have hxs : 0 ≤ Parisi.Spatial.eta d * Parisi.Spatial.hMoment p d L i m +
      Real.sqrt (Parisi.Spatial.rho d L) := add_nonneg hx hs
  have h1 := mul_le_mul hB1 hfl hs hB0
  have h2 := mul_le_mul_of_nonneg_right hB2 hxs
  have h3 := mul_le_mul_of_nonneg_left hfl hB0
  have h4 := mul_nonneg hB0 hx
  unfold Parisi.oePinRate
  linarith

end Parisi.OddExpansion.Proofs
