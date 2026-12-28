module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

private noncomputable def stepCoeff (k : ℕ) (i : ℕ) : ℝ :=
  (if i + 1 = k then 1 else 0) - (if i + 1 = k + 1 then 1 else 0)

private theorem centered_rowSum {d : Parisi.Dim} {L : Parisi.Side}
    (hSF : Parisi.Spatial.SpectrumFacts d L) (x : Parisi.Torus d L) :
    ∑ y, Parisi.Spatial.centered d L x y = 0 := by
  unfold Parisi.Spatial.SpectrumFacts at hSF
  exact (hSF.2.2.2.2.2.2.1 x).2

private theorem sign_allPlus {d : Parisi.Dim} {L : Parisi.Side} (y : Parisi.Torus d L) :
    Parisi.sign (Parisi.Local.allPlus (Parisi.Torus d L) y) = 1 := by
  simp [Parisi.sign, Parisi.Local.allPlus]

private theorem projectedDifference_allPlus_eq {d : Parisi.Dim} {L : Parisi.Side} (k : ℕ)
    (x : Parisi.Torus d L) (z : Parisi.Spatial.Inputs d L → ℝ) :
    Parisi.Spatial.projectedDifference k z (Parisi.Local.allPlus (Parisi.Torus d L)) x =
      ∑ i : Fin (Parisi.Spatial.depth d), ∑ y,
        (Parisi.Spatial.centered d L x y * stepCoeff k i.val) * Parisi.Spatial.pathPart z i y := by
  unfold Parisi.Spatial.projectedDifference Parisi.Spatial.act Parisi.Spatial.signedVec
  unfold Parisi.Spatial.increment
  simp only [sign_allPlus, one_mul, Pi.sub_apply]
  rw [show (∑ i : Fin (Parisi.Spatial.depth d), ∑ y,
        (Parisi.Spatial.centered d L x y * stepCoeff k i.val) *
          Parisi.Spatial.pathPart z i y) =
      ∑ y, ∑ i : Fin (Parisi.Spatial.depth d),
        (Parisi.Spatial.centered d L x y * stepCoeff k i.val) *
          Parisi.Spatial.pathPart z i y from Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold stepCoeff
  split_ifs <;> ring

public theorem auxPathProjCenter : Parisi.auxPathProjCenterStatement := by
  intro d L Q hSF hint hmean k x
  have hI : ∀ (i : Fin (Parisi.Spatial.depth d)) (y : Parisi.Torus d L),
      MeasureTheory.Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
        (Parisi.Spatial.centered d L x y * stepCoeff k i.val) *
          Parisi.Spatial.pathPart z i y) Q.toMeasure :=
    fun i y => (hint (Sum.inr (i, y))).const_mul _
  have hS : ∀ i : Fin (Parisi.Spatial.depth d),
      MeasureTheory.Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ => ∑ y,
        (Parisi.Spatial.centered d L x y * stepCoeff k i.val) *
          Parisi.Spatial.pathPart z i y) Q.toMeasure :=
    fun i => MeasureTheory.integrable_finsetSum _ (fun y _ => hI i y)
  simp only [projectedDifference_allPlus_eq]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => hS i)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [MeasureTheory.integral_finsetSum _ (fun y _ => hI i y)]
  calc ∑ y, ∫ z, (Parisi.Spatial.centered d L x y * stepCoeff k i.val) *
        Parisi.Spatial.pathPart z i y ∂Q.toMeasure
      = ∑ y, Parisi.Spatial.centered d L x y *
          (stepCoeff k i.val * ∫ z, Parisi.Spatial.pathPart z i 0 ∂Q.toMeasure) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [MeasureTheory.integral_const_mul, hmean i y 0]
        ring
    _ = (∑ y, Parisi.Spatial.centered d L x y) *
          (stepCoeff k i.val * ∫ z, Parisi.Spatial.pathPart z i 0 ∂Q.toMeasure) :=
        (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [centered_rowSum hSF x, zero_mul]

end Parisi.AuxPath.Proofs
