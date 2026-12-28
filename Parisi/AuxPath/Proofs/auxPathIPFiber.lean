module
public import Parisi.AuxPath.Statements.IPKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Parisi.AuxPath.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.AuxPath.IP

section Helpers

variable {d : Dim} {L : Side}

theorem auxFiber_exp_perturb_le (f g t c : ℝ) (hg : |g| ≤ 1) (ht : |t| ≤ c) :
    Real.exp (f + t * g) ≤ Real.exp f * Real.exp c := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hc : 0 ≤ c := le_trans (abs_nonneg t) ht
  have h1 : |t * g| ≤ c := by
    rw [abs_mul]
    exact (mul_le_mul ht hg (abs_nonneg g) hc).trans_eq (mul_one c)
  linarith [le_abs_self (t * g)]

theorem auxFiber_abs_perturb_mul_le (f g t c : ℝ) (hg : |g| ≤ 1) (ht : |t| ≤ c) :
    |Real.exp (f + t * g) * g| ≤ Real.exp f * Real.exp c := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (f + t * g) * |g| ≤ Real.exp (f + t * g) * 1 :=
        mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
    _ = Real.exp (f + t * g) := mul_one _
    _ ≤ Real.exp f * Real.exp c := auxFiber_exp_perturb_le f g t c hg ht

theorem auxFiber_partition_pos {V : Type} [Fintype V] [DecidableEq V]
    (H : Spin V → ℝ) : 0 < partition H := by
  unfold partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

theorem auxFiber_abs_le_of_mem_ball {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) : |t| ≤ 1 := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  exact ht.le

theorem auxFiber_measurable_pathAt (k : ℕ) (x : Torus d L) :
    Measurable (fun z : Path d L => pathAt z k x) := by
  have key : ∀ i : Fin (depth d),
      Measurable (fun z : Path d L => if i.val < k then z i x else 0) := by
    intro i
    by_cases h : i.val < k
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply x).comp (measurable_pi_apply i)
    · simp only [h, ↓reduceIte]
      exact measurable_const
  show Measurable (fun z : Path d L =>
    Real.sqrt (delta d) * ∑ i, if i.val < k then z i x else 0)
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => key i)

theorem auxFiber_measurable_fieldEnergy (H : Energy d L) (s : ℝ) (σ : Spin (Torus d L)) :
    Measurable (fun z : Path d L => fieldEnergy H s z σ) := by
  show Measurable (fun z : Path d L => H σ + ∑ x, s * pathAt z (depth d) x * Parisi.sign (σ x))
  exact measurable_const.add (Finset.measurable_sum _ fun x _ =>
    (measurable_const.mul (auxFiber_measurable_pathAt (depth d) x)).mul measurable_const)

theorem auxFiber_measurable_test (F : TestFn d L)
    (hm : Measurable (fun w : Path d L × Spin (Torus d L) => F w.1 w.2))
    (σ : Spin (Torus d L)) : Measurable (fun z : Path d L => F z σ) :=
  hm.comp (measurable_id.prodMk measurable_const)

theorem auxFiber_measurable_shifted (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hm : Measurable (fun w : Path d L × Spin (Torus d L) => F w.1 w.2)) (t : ℝ) :
    Measurable (fun z : Path d L => shifted H s F t z) := by
  show Measurable (fun z : Path d L => ∑ σ, Real.exp (fieldEnergy H s z σ + t * F z σ))
  exact Finset.measurable_sum _ fun σ _ =>
    Real.continuous_exp.measurable.comp ((auxFiber_measurable_fieldEnergy H s σ).add
      (measurable_const.mul (auxFiber_measurable_test F hm σ)))

theorem auxFiber_measurable_signed (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hm : Measurable (fun w : Path d L × Spin (Torus d L) => F w.1 w.2)) (t : ℝ) :
    Measurable (fun z : Path d L =>
      ∑ σ, Real.exp (fieldEnergy H s z σ + t * F z σ) * F z σ) :=
  Finset.measurable_sum _ fun σ _ =>
    (Real.continuous_exp.measurable.comp ((auxFiber_measurable_fieldEnergy H s σ).add
      (measurable_const.mul (auxFiber_measurable_test F hm σ)))).mul
      (auxFiber_measurable_test F hm σ)

theorem auxFiber_shifted_pos (H : Energy d L) (s : ℝ) (F : TestFn d L) (t : ℝ)
    (z : Path d L) : 0 < shifted H s F t z := by
  unfold shifted
  exact auxFiber_partition_pos _

theorem auxFiber_shifted_le (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hb : ∀ (z : Path d L) (σ : Spin (Torus d L)), |F z σ| ≤ 1) (t c : ℝ) (ht : |t| ≤ c)
    (z : Path d L) : shifted H s F t z ≤ Real.exp c * base H s z := by
  unfold shifted base partition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  exact (auxFiber_exp_perturb_le (fieldEnergy H s z σ) (F z σ) t c (hb z σ) ht).trans_eq
    (mul_comm _ _)

theorem auxFiber_signed_le (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hb : ∀ (z : Path d L) (σ : Spin (Torus d L)), |F z σ| ≤ 1) (t : ℝ) (ht : |t| ≤ 1)
    (z : Path d L) :
    |∑ σ, Real.exp (fieldEnergy H s z σ + t * F z σ) * F z σ| ≤ Real.exp 1 * base H s z := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold base partition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  exact (auxFiber_abs_perturb_mul_le (fieldEnergy H s z σ) (F z σ) t 1 (hb z σ) ht).trans_eq
    (mul_comm _ _)

theorem auxFiber_hasDerivAt_perturb {X : Type} [Fintype X] (f g : X → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => ∑ i, Real.exp (f i + τ * g i))
      (∑ i, Real.exp (f i + t * g i) * g i) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun τ : ℝ => f i + τ * g i) (g i) t :=
    (hasDerivAt_mul_const (g i)).const_add (f i)
  exact h1.exp

end Helpers

public theorem auxPathIPFiber : Parisi.auxPathIPFiberStatement := by
  unfold Parisi.auxPathIPFiberStatement
  intro d L A iA μ iμ z hz H s F hF hint _
  unfold unitTest at hF
  obtain ⟨hm, hb⟩ := hF

  have hI : ∀ t : ℝ, Integrable (fun a => shifted H s F t (z a)) μ := by
    intro t
    refine Integrable.mono' (hint.const_mul (Real.exp |t|)) ?_ ?_
    · exact ((auxFiber_measurable_shifted H s F hm t).comp hz).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun a => ?_)
      show ‖shifted H s F t (z a)‖ ≤ Real.exp |t| * base H s (z a)
      rw [Real.norm_of_nonneg (auxFiber_shifted_pos H s F t (z a)).le]
      exact auxFiber_shifted_le H s F hb t |t| le_rfl (z a)

  have hP : ∀ t : ℝ, 0 < ∫ a, shifted H s F t (z a) ∂μ := by
    intro t
    have hnn : (0 : A → ℝ) ≤ fun a => shifted H s F t (z a) :=
      Pi.le_def.mpr fun a => (auxFiber_shifted_pos H s F t (z a)).le
    rw [integral_pos_iff_support_of_nonneg hnn (hI t)]
    have hsupp : Function.support (fun a => shifted H s F t (z a)) = Set.univ :=
      Set.eq_univ_of_forall fun a => (auxFiber_shifted_pos H s F t (z a)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  refine ⟨fun t => ⟨hI t, hP t⟩, ?_⟩

  have hmeasEv : ∀ᶠ t in nhds (0 : ℝ),
      AEStronglyMeasurable (fun a => shifted H s F t (z a)) μ :=
    Filter.Eventually.of_forall fun t =>
      ((auxFiber_measurable_shifted H s F hm t).comp hz).aestronglyMeasurable
  have hF0 : AEStronglyMeasurable
      (fun a => ∑ σ, Real.exp (fieldEnergy H s (z a) σ + (0 : ℝ) * F (z a) σ) * F (z a) σ) μ :=
    ((auxFiber_measurable_signed H s F hm 0).comp hz).aestronglyMeasurable
  have hbnd : ∀ᵐ a ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖∑ σ, Real.exp (fieldEnergy H s (z a) σ + t * F (z a) σ) * F (z a) σ‖ ≤
        Real.exp 1 * base H s (z a) := by
    refine Filter.Eventually.of_forall (fun a t ht => ?_)
    rw [Real.norm_eq_abs]
    exact auxFiber_signed_le H s F hb t (auxFiber_abs_le_of_mem_ball ht) (z a)
  have hbi : Integrable (fun a => Real.exp 1 * base H s (z a)) μ := hint.const_mul _
  have hdiff : ∀ᵐ a ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun τ => shifted H s F τ (z a))
        (∑ σ, Real.exp (fieldEnergy H s (z a) σ + t * F (z a) σ) * F (z a) σ) t := by
    refine Filter.Eventually.of_forall (fun a t _ => ?_)
    exact auxFiber_hasDerivAt_perturb (fun σ => fieldEnergy H s (z a) σ)
      (fun σ => F (z a) σ) t
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t a => shifted H s F t (z a))
    (F' := fun t a => ∑ σ, Real.exp (fieldEnergy H s (z a) σ + t * F (z a) σ) * F (z a) σ)
    (bound := fun a => Real.exp 1 * base H s (z a)) (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
    hmeasEv (hI 0) hF0 hbnd hbi hdiff
  refine key.2.congr_deriv ?_
  congr 1
  funext a
  simp only [signedSum, zero_mul, add_zero]

end Parisi.AuxPath.Proofs
