module
public import Parisi.AuxPath.Statements.IPKernel

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi
open Parisi.AuxPath.IP

private lemma unit_mul_le_abs (t u F : ℝ) (hF : |F| ≤ 1) :
    (t - u) * F ≤ |t - u| := by
  calc (t - u) * F ≤ |(t - u) * F| := le_abs_self _
    _ = |t - u| * |F| := abs_mul _ _
    _ ≤ |t - u| * 1 := mul_le_mul_of_nonneg_left hF (abs_nonneg _)
    _ = |t - u| := mul_one _

private lemma exp_shift_le (a F t u : ℝ) (h : (t - u) * F ≤ |t - u|) :
    Real.exp (a + t * F) ≤ Real.exp |t - u| * Real.exp (a + u * F) := by
  have e : Real.exp (a + t * F) = Real.exp (a + u * F) * Real.exp ((t - u) * F) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, mul_comm (Real.exp |t - u|)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (Real.exp_pos _).le

private lemma shifted_le_exp_mul {d : Dim} {L : Side} (H : Energy d L) (s : ℝ)
    (F : TestFn d L) (hF : ∀ (z : Spatial.Path d L) (σ : Spin (Torus d L)), |F z σ| ≤ 1)
    (t u : ℝ) (z : Spatial.Path d L) :
    shifted H s F t z ≤ Real.exp |t - u| * shifted H s F u z := by
  unfold shifted partition
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  exact exp_shift_le (fieldEnergy H s z σ) (F z σ) t u (unit_mul_le_abs t u (F z σ) (hF z σ))

private lemma integral_le_exp_mul {A : Type} [MeasurableSpace A] (μ : Measure A)
    (f g : A → ℝ) (c : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ a, f a ≤ Real.exp c * g a) :
    ∫ a, f a ∂μ ≤ Real.exp c * ∫ a, g a ∂μ := by
  calc ∫ a, f a ∂μ ≤ ∫ a, Real.exp c * g a ∂μ := integral_mono hf (hg.const_mul _) h
    _ = Real.exp c * ∫ a, g a ∂μ := by rw [integral_const_mul]

private lemma log_le_add_of_le {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ Real.exp c * y) : Real.log x ≤ c + Real.log y := by
  calc Real.log x ≤ Real.log (Real.exp c * y) := Real.log_le_log hx h
    _ = Real.log (Real.exp c) + Real.log y := Real.log_mul (Real.exp_pos c).ne' hy.ne'
    _ = c + Real.log y := by rw [Real.log_exp]

public theorem auxPathIPLipschitz : Parisi.auxPathIPLipschitzStatement := by
  intro d L A _ μ _ z _ H s F hF hI
  have hF1 : ∀ (z' : Spatial.Path d L) (σ : Spin (Torus d L)), |F z' σ| ≤ 1 := hF.2
  have hup : ∀ t u : ℝ, Real.log (∫ a, shifted H s F t (z a) ∂μ) ≤
      |t - u| + Real.log (∫ a, shifted H s F u (z a) ∂μ) := by
    intro t u
    exact log_le_add_of_le (hI t).2 (hI u).2
      (integral_le_exp_mul μ _ _ |t - u| (hI t).1 (hI u).1
        (fun a => shifted_le_exp_mul H s F hF1 t u (z a)))
  refine lipschitzWith_iff_dist_le_mul.2 fun t u => ?_
  show dist (Real.log (∫ a, shifted H s F t (z a) ∂μ))
      (Real.log (∫ a, shifted H s F u (z a) ∂μ)) ≤ ((1 : NNReal) : ℝ) * dist t u
  have h1 := hup t u
  have h2 := hup u t
  rw [abs_sub_comm u t] at h2
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith

end Parisi.AuxPath.Proofs
