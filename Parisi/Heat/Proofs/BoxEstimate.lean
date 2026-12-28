module
public import Parisi.Heat.Statements.Product

namespace Parisi.Heat.Proofs

open Parisi.Local

private lemma heatPoint_diag_apply {I : Type} (q : I → ℝ) (z : I → ℝ) (i : I) :
    heatPoint q q 0 z i = Real.sqrt (q i) * z i := by
  simp [heatPoint]

private lemma coord_bound {I : Type} (R : ℝ) (q : I → ℝ) (hq : ∀ j, |q j| ≤ R)
    (z : I → ℝ) (j : I) :
    |Real.sqrt (q j) * z j| ≤ Real.sqrt R * |z j| := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) (hq j))

private lemma sum_bound {I : Type} [Fintype I] (R : ℝ) (q : I → ℝ) (hq : ∀ j, |q j| ≤ R)
    (z : I → ℝ) :
    ∑ j, |Real.sqrt (q j) * z j| ≤ (1 + Real.sqrt R) * ∑ j, |z j| := by
  have hR : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
  have hM : Real.sqrt R ≤ 1 + Real.sqrt R := by linarith
  calc ∑ j, |Real.sqrt (q j) * z j| ≤ ∑ j, Real.sqrt R * |z j| :=
        Finset.sum_le_sum fun j _ => coord_bound R q hq z j
    _ = Real.sqrt R * ∑ j, |z j| := by rw [Finset.mul_sum]
    _ ≤ (1 + Real.sqrt R) * ∑ j, |z j| := by
        refine mul_le_mul_of_nonneg_right hM ?_
        exact Finset.sum_nonneg fun j _ => abs_nonneg _

private lemma envelope_diag_le {I : Type} [Fintype I] (C R : ℝ) (hC : 0 < C)
    (q : I → ℝ) (hq : ∀ j, |q j| ≤ R) (z : I → ℝ) :
    envelope C (heatPoint q q 0 z) ≤ envelope (C * (1 + Real.sqrt R)) z := by
  unfold envelope
  apply Real.exp_le_exp.mpr
  have hA : ∑ i, |heatPoint q q 0 z i| ≤ (1 + Real.sqrt R) * ∑ i, |z i| := by
    simp only [heatPoint_diag_apply]
    exact sum_bound R q hq z
  have hB : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hM : 1 ≤ 1 + Real.sqrt R := by linarith [Real.sqrt_nonneg R]
  have hC' : 0 ≤ C := hC.le
  nlinarith [mul_le_mul_of_nonneg_left hA hC', mul_nonneg hC' (sub_nonneg.mpr hM)]

public theorem BoxEstimate : Parisi.Heat.BoxEstimateStatement := by
  unfold Parisi.Heat.BoxEstimateStatement
  intro I _ C R hC _hR
  exact ⟨C * (1 + Real.sqrt R), fun q hq z => envelope_diag_le C R hC q hq z⟩

end Parisi.Heat.Proofs
