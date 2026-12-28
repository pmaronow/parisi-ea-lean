module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

private theorem stf_sign_decide_mul (t s : Bool) :
    Parisi.sign (decide (t = s)) * Parisi.sign t = Parisi.sign s := by
  cases t <;> cases s <;> simp [Parisi.sign]

private theorem stf_pathAt_signed {d : Parisi.Dim} {L : Parisi.Side}
    (τ : Parisi.Spin (Parisi.Torus d L)) (P : Parisi.Spatial.Path d L) (k : ℕ) :
    Parisi.Spatial.pathAt (fun i => Parisi.Spatial.signedVec τ (P i)) k =
      Parisi.Spatial.signedVec τ (Parisi.Spatial.pathAt P k) := by
  funext x
  simp only [Parisi.Spatial.pathAt, Parisi.Spatial.signedVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

private theorem stf_twist_signedVec {d : Parisi.Dim} {L : Parisi.Side}
    (τ σ : Parisi.Spin (Parisi.Torus d L)) (x : Parisi.Spatial.Vec d L) :
    Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.signedVec τ x)
        (Parisi.Local.spinProduct τ σ) =
      Parisi.Spatial.twist (fun _ => 1) x σ := by
  unfold Parisi.Spatial.twist
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : Parisi.sign (Parisi.Local.spinProduct τ σ v) * Parisi.sign (τ v) =
      Parisi.sign (σ v) :=
    stf_sign_decide_mul (τ v) (σ v)
  show 1 * (Parisi.sign (τ v) * x v) * Parisi.sign (Parisi.Local.spinProduct τ σ v) =
    1 * x v * Parisi.sign (σ v)
  linear_combination (x v) * h

private theorem stf_field_gauge {d : Parisi.Dim} {L : Parisi.Side}
    (τ : Parisi.Spin (Parisi.Torus d L)) (z : Parisi.Spatial.Inputs d L → ℝ)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.ST.field d L
        (Parisi.ST.jointMap (Parisi.Local.gaugeNoise τ) (Parisi.Spatial.signedVec τ) z)
        (Parisi.Local.spinProduct τ σ) =
      Parisi.ST.field d L z σ := by
  have hp : Parisi.Spatial.pathPart
      (Parisi.ST.jointMap (Parisi.Local.gaugeNoise τ) (Parisi.Spatial.signedVec τ) z) =
      fun i => Parisi.Spatial.signedVec τ (Parisi.Spatial.pathPart z i) := by
    funext i x
    rfl
  unfold Parisi.ST.field
  rw [hp, stf_pathAt_signed]
  exact stf_twist_signedVec τ σ (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z)
    (Parisi.Spatial.depth d))

private theorem stf_plusEval_eq {d : Parisi.Dim} {L : Parisi.Side}
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    Parisi.ST.plusEval (Parisi.ST.field d L) z =
      ∑ x : Parisi.Torus d L, ∑ i : Fin (Parisi.Spatial.depth d),
        Real.sqrt (Parisi.Spatial.delta d) * z (Sum.inr (i, x)) := by
  unfold Parisi.ST.plusEval Parisi.ST.field
  unfold Parisi.Spatial.twist
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : Parisi.sign (Parisi.Local.allPlus (Parisi.Torus d L) x) = 1 := by
    simp [Parisi.Local.allPlus, Parisi.sign]
  rw [hs, mul_one, one_mul]
  simp only [Parisi.Spatial.pathAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt, Parisi.Spatial.pathPart]

private theorem stf_measurable_plusEval {d : Parisi.Dim} {L : Parisi.Side} :
    Measurable (Parisi.ST.plusEval (Parisi.ST.field d L)) := by
  have h : Parisi.ST.plusEval (Parisi.ST.field d L) = fun z =>
      ∑ x : Parisi.Torus d L, ∑ i : Fin (Parisi.Spatial.depth d),
        Real.sqrt (Parisi.Spatial.delta d) * z (Sum.inr (i, x)) :=
    funext stf_plusEval_eq
  rw [h]
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => ?_
  exact measurable_const.mul (measurable_pi_apply _)

public theorem StFieldGauge : Parisi.StFieldGaugeStatement := by
  unfold Parisi.StFieldGaugeStatement
  intro d L
  refine ⟨?_, stf_measurable_plusEval⟩
  unfold Parisi.ST.GaugeJoint
  intro τ z σ
  exact stf_field_gauge τ z σ

end Parisi.SingleTransfer.Proofs
