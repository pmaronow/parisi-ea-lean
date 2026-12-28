module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

private theorem regTiltBoundReal {I : Type} [Fintype I] (w E : I → ℝ) (D q : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 < D) (hinv : 1 ≤ D * ∑ i, w i * Real.exp (-E i)) :
    ∑ i, (w i * Real.exp (E i) / D) * Real.exp (q * E i) ≤
      ∑ i, ∑ j, w i * w j * Real.exp ((1 + q) * E i - E j) := by
  have hA : 1 / D ≤ ∑ j, w j * Real.exp (-E j) := by
    rw [div_le_iff₀ hD]
    linarith [mul_comm D (∑ j, w j * Real.exp (-E j))]
  have hB : 0 ≤ ∑ i, w i * Real.exp ((1 + q) * E i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_nonneg _)
  have hL : ∑ i, (w i * Real.exp (E i) / D) * Real.exp (q * E i) =
      1 / D * ∑ i, w i * Real.exp ((1 + q) * E i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : Real.exp ((1 + q) * E i) = Real.exp (E i) * Real.exp (q * E i) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have hR : ∑ i, ∑ j, w i * w j * Real.exp ((1 + q) * E i - E j) =
      (∑ i, w i * Real.exp ((1 + q) * E i)) * ∑ j, w j * Real.exp (-E j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hL, hR]
  exact (mul_le_mul_of_nonneg_right hA hB).trans_eq (mul_comm _ _)

public theorem RegTiltMajorant : Parisi.RegTiltMajorantStatement := by
  unfold Parisi.RegTiltMajorantStatement
  intro p C s q a z g hone hD htilt hinv
  have hW : ∀ σ, 0 ≤ regW p s z σ := fun σ => by
    unfold regW
    exact ENNReal.toReal_nonneg
  have hsec : regSection p s q a (z, g) =
      ∑ σ, (regW p s z σ * Real.exp (Local.incident p s.D.K s.i g σ) / regDenom p s z g) *
        Real.exp (q * Local.incident p s.D.K s.i g σ) := by
    refine (hone (regTilt p s (z, g)) a
      (fun σ => Real.exp (q * Local.incident p s.D.K s.i g σ))).2.trans
      (Finset.sum_congr rfl fun σ _ => ?_)
    rw [htilt σ]
  rw [hsec]
  exact regTiltBoundReal (regW p s z) (Local.incident p s.D.K s.i g) (regDenom p s z g) q
    hW hD hinv

end Parisi.Regression.Proofs
