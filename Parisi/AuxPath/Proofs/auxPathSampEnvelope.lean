module
public import Parisi.AuxPath.Statements.Sampling

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma measurable_twist_one (d : Parisi.Dim) (L : Parisi.Side)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Measurable (fun y : Parisi.Spatial.Vec d L => Parisi.Spatial.twist (fun _ => 1) y σ) := by
  unfold Parisi.Spatial.twist
  exact Finset.measurable_fun_sum _ fun x _ =>
    ((measurable_pi_apply x).const_mul _).mul_const _

private lemma measurable_posAt (d : Parisi.Dim) (L : Parisi.Side) (s : ℝ)
    (x : Parisi.Spatial.Vec d L) (k : ℕ) :
    Measurable (fun w : Fin (Parisi.Spatial.depth d) → Parisi.Spatial.Vec d L =>
      Parisi.AuxPath.posAt s x w k) := by
  refine Measurable.of_eval fun a => ?_
  simp only [Parisi.AuxPath.posAt]
  refine measurable_const.add (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => ?_))
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply a).comp (measurable_pi_apply i)
  · simp only [h, ↓reduceIte]
    exact measurable_const

private lemma measurable_payout (d : Parisi.Dim) (L : Parisi.Side)
    (H : Parisi.AuxPath.Cube d L → ℝ) (s t : ℝ)
    (F : Parisi.AuxPath.Pay d L (Parisi.Spatial.depth d))
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Parisi.AuxPath.payout H s 0 F t) := by
  unfold Parisi.AuxPath.payout Parisi.partition Parisi.AuxPath.endEnergy
  have hFs : ∀ σ : Parisi.AuxPath.Cube d L,
      Measurable (fun w : Fin (Parisi.Spatial.depth d) → Parisi.Spatial.Vec d L => F w σ) :=
    fun σ => hF.comp measurable_prodMk_right
  have hTw : ∀ σ : Parisi.AuxPath.Cube d L,
      Measurable (fun w : Fin (Parisi.Spatial.depth d) → Parisi.Spatial.Vec d L =>
        Parisi.Spatial.twist (fun _ => 1)
          (Parisi.AuxPath.posAt s 0 w (Parisi.Spatial.depth d)) σ) :=
    fun σ => (measurable_twist_one d L σ).comp
      (measurable_posAt d L s 0 (Parisi.Spatial.depth d))
  refine Measurable.log (Finset.measurable_fun_sum _ fun σ _ => Measurable.exp ?_)
  exact (measurable_const.add (hTw σ)).add (measurable_const.mul (hFs σ))

private lemma measurable_sampBudget (d : Parisi.Dim) (L : Parisi.Side) (s : ℝ) :
    Measurable (fun y : Parisi.Spatial.Vec d L => Parisi.AuxPath.sampBudget d L s y) := by
  unfold Parisi.AuxPath.sampBudget
  exact measurable_const.mul (measurable_const.add
    (Finset.measurable_fun_sum _ fun x _ =>
      continuous_abs.measurable.comp (measurable_pi_apply x)))

private lemma sampBudget_nonneg (d : Parisi.Dim) (L : Parisi.Side) (s : ℝ)
    (y : Parisi.Spatial.Vec d L) : 0 ≤ Parisi.AuxPath.sampBudget d L s y := by
  unfold Parisi.AuxPath.sampBudget
  exact mul_nonneg (abs_nonneg _)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => abs_nonneg _))

private lemma integrable_exp_sampBudget (hG : Parisi.Contracts.GaussianStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (s : ℝ) :
    Integrable (fun y : Parisi.Spatial.Vec d L => Real.exp (Parisi.AuxPath.sampBudget d L s y))
      (Parisi.iid (Parisi.Torus d L)).toMeasure :=
  hG.2.1 (Parisi.Torus d L) |s * Real.sqrt (Parisi.Spatial.delta d)|

public theorem auxPathSampEnvelope : Parisi.auxPathSampEnvelopeStatement := by
  unfold Parisi.auxPathSampEnvelopeStatement
  intro hSpin hGrowth hG d L H s F hF t
  unfold Parisi.Cascade.MarkEnvelope
  obtain ⟨A, hA⟩ := hGrowth d L H s F hF t
  refine ⟨measurable_payout d L H s t F hF.2.1,
    Real.log (Fintype.card (Parisi.Spin (Parisi.Torus d L))) + A,
    fun _ => Parisi.AuxPath.sampBudget d L s,
    fun _ => ⟨measurable_sampBudget d L s, fun y => sampBudget_nonneg d L s y,
      integrable_exp_sampBudget hG d L s⟩, ?_⟩
  intro y
  obtain ⟨_, hlog⟩ := hSpin (Parisi.Torus d L)
    (fun σ => Parisi.AuxPath.endEnergy H (Parisi.AuxPath.posAt s 0 y (Parisi.Spatial.depth d)) σ
      + t * F y σ)
    (A + ∑ i, Parisi.AuxPath.sampBudget d L s (y i))
    (fun σ => hA y σ)
  show |Real.log (Parisi.partition (fun σ =>
      Parisi.AuxPath.endEnergy H (Parisi.AuxPath.posAt s 0 y (Parisi.Spatial.depth d)) σ
        + t * F y σ))| ≤
    Real.log (Fintype.card (Parisi.Spin (Parisi.Torus d L))) + A +
      ∑ i, Parisi.AuxPath.sampBudget d L s (y i)
  linarith [hlog]

end Parisi.AuxPath.Proofs
