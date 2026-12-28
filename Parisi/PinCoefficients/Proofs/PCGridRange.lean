module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Filter

private lemma exp_sq_bound (D : ℝ) (b : ℕ) (hD : 1 ≤ D) (hb : (b:ℝ) ≤ D) :
    (b:ℝ) + 1 ≤ Real.exp (D ^ 2) := by
  have h1 : D ^ 2 + 1 ≤ Real.exp (D ^ 2) := by
    have := Real.add_one_le_exp (D ^ 2)
    linarith
  have h2 : D ≤ D ^ 2 := by nlinarith
  linarith

private lemma eventually_log_large (p : Parisi.Parameters) :
    ∀ᶠ d : Parisi.Dim in atTop,
      1 ≤ Real.log (d.val : ℝ) ∧ 128 * p.t / p.γ ≤ Real.log (d.val : ℝ) := by
  have hlog : Tendsto (fun d : Parisi.Dim => Real.log (d.val : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  exact (hlog.eventually_ge_atTop 1).and (hlog.eventually_ge_atTop (128 * p.t / p.γ))

private lemma gridRange_of_log (p : Parisi.Parameters) (d : Parisi.Dim) (b : ℕ)
    (h1 : 1 ≤ Real.log (d.val : ℝ)) (h2 : 128 * p.t / p.γ ≤ Real.log (d.val : ℝ))
    (hb : (b:ℝ) ≤ Real.sqrt (Real.log (d.val : ℝ))) :
    Parisi.PC.gridRange p d b := by
  have hbD : (b:ℝ) ≤ Real.log (d.val : ℝ) :=
    le_trans hb (Real.sqrt_le_self_iff.mpr (Or.inr h1))
  have hD0 : 0 ≤ Real.log (d.val : ℝ) := by linarith
  have hγD : 128 * p.t ≤ Real.log (d.val : ℝ) * p.γ := (div_le_iff₀ p.hγ).mp h2
  have hdpos : (0:ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.pos
  have hexp : Real.exp (Real.log (d.val : ℝ)) = (d.val : ℝ) := Real.exp_log hdpos
  have hquad := Real.quadratic_le_exp_of_nonneg hD0
  rw [hexp] at hquad
  have hsq : (Real.log (d.val : ℝ)) ^ 2 / 2 ≤ (d.val : ℝ) := by nlinarith
  unfold Parisi.PC.gridRange Parisi.PC.tau
  refine ⟨?_, ?_⟩
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact exp_sq_bound _ b h1 hbD
  · have e1 : p.γ * ((Real.log (d.val : ℝ)) ^ 2 / 2) ≤ p.γ * (d.val : ℝ) :=
      mul_le_mul_of_nonneg_left hsq p.hγ.le
    have e2 : Real.log (d.val : ℝ) * (128 * p.t) ≤
        Real.log (d.val : ℝ) * (Real.log (d.val : ℝ) * p.γ) :=
      mul_le_mul_of_nonneg_left hγD hD0
    have e3 : p.t * (b:ℝ) ≤ p.t * Real.log (d.val : ℝ) :=
      mul_le_mul_of_nonneg_left hbD p.ht.le
    nlinarith [e1, e2, e3]

public theorem PCGridRange : Parisi.PCGridRangeStatement := by
  unfold Parisi.PCGridRangeStatement
  intro p
  filter_upwards [eventually_log_large p] with d hd
  intro b hb
  exact gridRange_of_log p d b hd.1 hd.2 hb

end Parisi.PinCoefficients.Proofs
