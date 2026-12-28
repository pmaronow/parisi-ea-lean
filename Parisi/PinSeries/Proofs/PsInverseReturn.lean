module
public import Parisi.PinSeries.Statements.Comparison

namespace Parisi.PinSeries.Proofs

public theorem PsInverseReturn : Parisi.PsInverseReturnStatement := by
  intro hcost p d L I _ _ G M B n U hU hinit μ D hF q hq hR

  have hR0 : ∀ z, Parisi.psRead B q U (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) =
      Real.rpow (((2:ℝ)^B.card)⁻¹) (-q) *
        Parisi.psEval (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) U := by
    intro z
    have h1 : (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)).toMeasure.real
        (Parisi.pinEvent B) = ((2:ℝ)^B.card)⁻¹ := (hinit z).1
    unfold Parisi.psRead
    rw [h1]

  have hI : (∫ z, Parisi.psRead B q U (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) ∂μ) =
      Real.rpow (((2:ℝ)^B.card)⁻¹) (-q) *
        ∫ z, Parisi.psEval (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) U ∂μ := by
    simp only [hR0]
    rw [MeasureTheory.integral_const_mul]

  have hEval : ∀ G' : Parisi.PsLaw d L, 0 ≤ Parisi.psEval G' U :=
    fun G' => MeasureTheory.integral_nonneg fun σ => hU σ
  have hFnn : 0 ≤ ∫ z, Parisi.psEval (G z) U ∂μ :=
    MeasureTheory.integral_nonneg fun z => hEval (G z)
  have hκ : 0 ≤ Real.rpow (((2:ℝ)^B.card)⁻¹) (-q) :=
    Real.rpow_nonneg (by positivity) _

  have h1 : (∫ z, Parisi.psRead B q U (G z) ∂μ) ≤
      Real.exp (Parisi.psFactor n q D) *
        ∫ z, Parisi.psRead B q U (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) ∂μ :=
    hR.2.2.1
  have h3 : (∫ z, Parisi.psEval (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) U ∂μ) ≤
      Real.exp (Parisi.psFactor n 0 D) * ∫ z, Parisi.psEval (G z) U ∂μ :=
    hF.2.2.2

  have hc : Real.exp (Parisi.psFactor n q (Parisi.psD p B.card)) *
      Real.rpow (((2:ℝ)^B.card)⁻¹) (-q) *
        Real.exp (Parisi.psFactor n 0 (Parisi.psD p B.card)) ≤
      Parisi.Spatial.pinCost (Parisi.psC p) B.card n q :=
    hcost p B.card n q hq
  calc (∫ z, Parisi.psRead B q U (G z) ∂μ)
      ≤ Real.exp (Parisi.psFactor n q D) *
          ∫ z, Parisi.psRead B q U (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) ∂μ := h1
    _ = Real.exp (Parisi.psFactor n q D) *
          (Real.rpow (((2:ℝ)^B.card)⁻¹) (-q) *
            ∫ z, Parisi.psEval (G (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) U ∂μ) := by
          rw [hI]
    _ ≤ Real.exp (Parisi.psFactor n q D) *
          (Real.rpow (((2:ℝ)^B.card)⁻¹) (-q) *
            (Real.exp (Parisi.psFactor n 0 D) * ∫ z, Parisi.psEval (G z) U ∂μ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hκ) (Real.exp_nonneg _)
    _ = (Real.exp (Parisi.psFactor n q (Parisi.psD p B.card)) *
          Real.rpow (((2:ℝ)^B.card)⁻¹) (-q) *
            Real.exp (Parisi.psFactor n 0 (Parisi.psD p B.card))) *
          ∫ z, Parisi.psEval (G z) U ∂μ := by
          ring
    _ ≤ Parisi.Spatial.pinCost (Parisi.psC p) B.card n q * ∫ z, Parisi.psEval (G z) U ∂μ :=
          mul_le_mul_of_nonneg_right hc hFnn

end Parisi.PinSeries.Proofs
