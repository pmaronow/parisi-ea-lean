module
public import Parisi.AuxPath.Statements.IPLog

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma abs_sign_bool (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma stepEnergy_measurable (d : Parisi.Dim) (L : Parisi.Side) (s : ℝ) :
    Measurable (Parisi.AuxPath.IP.stepEnergy d L s) := by
  refine Measurable.of_eval (fun σ => ?_)
  show Measurable (fun c : Parisi.Torus d L → ℝ =>
    ∑ x, s * Real.sqrt (Parisi.Spatial.delta d) * c x * Parisi.sign (σ x))
  refine Finset.measurable_sum _ (fun x _ => ?_)
  exact ((measurable_pi_apply x).const_mul _).mul_const _

private lemma stepEnergy_norm_le (d : Parisi.Dim) (L : Parisi.Side) (s : ℝ)
    (y : Parisi.Torus d L → ℝ) :
    ‖Parisi.AuxPath.IP.stepEnergy d L s y‖ ≤
      |s * Real.sqrt (Parisi.Spatial.delta d)| * ∑ x, |y x| := by
  rw [pi_norm_le_iff_of_nonneg
    (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun x _ => abs_nonneg _))]
  intro σ
  rw [Real.norm_eq_abs]
  dsimp only [Parisi.AuxPath.IP.stepEnergy, Parisi.Spatial.twist]
  calc |∑ x, s * Real.sqrt (Parisi.Spatial.delta d) * y x * Parisi.sign (σ x)|
      ≤ ∑ x, |s * Real.sqrt (Parisi.Spatial.delta d) * y x * Parisi.sign (σ x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |s * Real.sqrt (Parisi.Spatial.delta d)| * |y x| := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [abs_mul, abs_mul, abs_sign_bool, mul_one]
    _ = |s * Real.sqrt (Parisi.Spatial.delta d)| * ∑ x, |y x| := by
        rw [Finset.mul_sum]

private lemma exp_norm_le_envelope (d : Parisi.Dim) (L : Parisi.Side) (s a : ℝ)
    (y : Parisi.Torus d L → ℝ) :
    Real.exp (a * ‖Parisi.AuxPath.IP.stepEnergy d L s y‖) ≤
      Parisi.Local.envelope (|a| * |s * Real.sqrt (Parisi.Spatial.delta d)|) y := by
  unfold Parisi.Local.envelope
  apply Real.exp_le_exp.mpr
  have hC0 : 0 ≤ |a| * |s * Real.sqrt (Parisi.Spatial.delta d)| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS : 0 ≤ ∑ x, |y x| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  have hb := stepEnergy_norm_le d L s y
  calc a * ‖Parisi.AuxPath.IP.stepEnergy d L s y‖
      ≤ |a| * ‖Parisi.AuxPath.IP.stepEnergy d L s y‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)
    _ ≤ |a| * (|s * Real.sqrt (Parisi.Spatial.delta d)| * ∑ x, |y x|) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg a)
    _ = (|a| * |s * Real.sqrt (Parisi.Spatial.delta d)|) * ∑ x, |y x| := by ring
    _ ≤ (|a| * |s * Real.sqrt (Parisi.Spatial.delta d)|) * (1 + ∑ x, |y x|) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0

public theorem auxPathIPMoment : Parisi.auxPathIPMomentStatement := by
  unfold Parisi.auxPathIPMomentStatement
  intro hg d L s
  unfold Parisi.Contracts.GaussianStatement at hg
  refine ⟨stepEnergy_measurable d L s, ?_⟩
  unfold OAI.IsingPerceptron.ExponentialNormMoments
  intro a
  show Integrable (fun E : Parisi.Spin (Parisi.Torus d L) → ℝ => Real.exp (a * ‖E‖))
    ((Parisi.iid (Parisi.Torus d L)).toMeasure.map (Parisi.AuxPath.IP.stepEnergy d L s))
  have hmeas : Measurable (Parisi.AuxPath.IP.stepEnergy d L s) :=
    stepEnergy_measurable d L s
  have hc : Continuous (fun E : Parisi.Spin (Parisi.Torus d L) → ℝ => Real.exp (a * ‖E‖)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  have hgm := hc.measurable
  have henv := hg.2.1 (Parisi.Torus d L) (|a| * |s * Real.sqrt (Parisi.Spatial.delta d)|)
  rw [integrable_map_measure hgm.aestronglyMeasurable hmeas.aemeasurable]
  refine Integrable.mono' henv (hgm.comp hmeas).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  show ‖Real.exp (a * ‖Parisi.AuxPath.IP.stepEnergy d L s y‖)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_norm_le_envelope d L s a y

end Parisi.AuxPath.Proofs
