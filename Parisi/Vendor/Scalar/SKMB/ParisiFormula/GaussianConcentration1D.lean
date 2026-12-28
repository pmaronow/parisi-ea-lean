-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SKMB.ParisiFormula.GaussianCosh
public import Parisi.Vendor.Scalar.SKMB.Lemmas.SpinGlass.gaussian_concentration

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open SYK

open scoped BigOperators NNReal

namespace SKMB.SpinGlass

theorem measurePreserving_funUnique_gaussian :
    MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ)
      (Measure.pi fun _ : Unit => gaussianReal 0 1) (gaussianReal 0 1) :=
  measurePreserving_funUnique (gaussianReal 0 1) Unit

theorem measurable_toLp_unit :
    Measurable (WithLp.toLp 2 : (Unit → ℝ) → EuclideanSpace ℝ Unit) := by
  rw [show (WithLp.toLp 2 : (Unit → ℝ) → EuclideanSpace ℝ Unit)
        = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Unit => ℝ)).symm from rfl]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Unit => ℝ)).symm.continuous.measurable

theorem integral_standardGaussianOnEuclidean_unit (G : EuclideanSpace ℝ Unit → ℝ)
    (hG : Measurable G) :
    (∫ x, G x ∂(standardGaussianMeasureOnEuclidean Unit))
      = ∫ z : ℝ, G (WithLp.toLp 2 (fun _ : Unit => z)) ∂(gaussianReal 0 1) := by
  classical
  rw [standardGaussianMeasureOnEuclidean, integral_map]
  ·
    have hfun : ∀ y : Unit → ℝ,
        G (WithLp.toLp 2 y)
          = (fun z : ℝ => G (WithLp.toLp 2 (fun _ : Unit => z)))
              (MeasurableEquiv.funUnique Unit ℝ y) := by
      intro y
      have : (fun _ : Unit => y default) = y := by
        funext u
        simp [Unique.eq_default u]
      simp [MeasurableEquiv.funUnique, this]
    calc (∫ y, G (WithLp.toLp 2 y) ∂(Measure.pi fun _ : Unit => gaussianReal 0 1))
        = ∫ y, (fun z : ℝ => G (WithLp.toLp 2 (fun _ : Unit => z)))
            (MeasurableEquiv.funUnique Unit ℝ y)
            ∂(Measure.pi fun _ : Unit => gaussianReal 0 1) := by
          exact integral_congr_ae (Filter.Eventually.of_forall hfun)
      _ = ∫ z : ℝ, G (WithLp.toLp 2 (fun _ : Unit => z)) ∂(gaussianReal 0 1) :=
          measurePreserving_funUnique_gaussian.integral_comp'
            (fun z : ℝ => G (WithLp.toLp 2 (fun _ : Unit => z)))
  · exact measurable_toLp_unit.aemeasurable
  · exact hG.aestronglyMeasurable

theorem dist_euclidean_unit (x y : EuclideanSpace ℝ Unit) :
    dist x y = |x default - y default| := by
  rw [EuclideanSpace.dist_eq]
  rw [Finset.sum_unique_nonempty] <;> simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem lipschitzWith_euclidean_unit {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (fun x : EuclideanSpace ℝ Unit => f (x default)) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [dist_euclidean_unit x y, Real.dist_eq]
  simpa [Real.dist_eq] using hf.dist_le_mul (x default) (y default)

theorem gaussianReal_mgf_le_of_lipschitz (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hLip : LipschitzWith L.toNNReal f) (hmeas : Measurable f) (t : ℝ) :
    mgf (fun z : ℝ => f z - ∫ y : ℝ, f y ∂(gaussianReal 0 1)) (gaussianReal 0 1) t
      ≤ Real.exp (L ^ 2 * t ^ 2 / 2) := by
  classical
  set F : EuclideanSpace ℝ Unit → ℝ := fun x => f (x default) with hFdef
  have hFmeas : Measurable F := hmeas.comp (by fun_prop)
  have hFlip : LipschitzWith L.toNNReal F := lipschitzWith_euclidean_unit hLip

  have hmean : (∫ x, F x ∂(standardGaussianMeasureOnEuclidean Unit))
      = ∫ y : ℝ, f y ∂(gaussianReal 0 1) := by
    rw [integral_standardGaussianOnEuclidean_unit F hFmeas]

  have hmgf : mgf (fun x => F x - ∫ y, F y ∂(standardGaussianMeasureOnEuclidean Unit))
      (standardGaussianMeasureOnEuclidean Unit) t
      = mgf (fun z : ℝ => f z - ∫ y : ℝ, f y ∂(gaussianReal 0 1)) (gaussianReal 0 1) t := by
    simp only [mgf]
    have hmeasG : Measurable
        (fun x : EuclideanSpace ℝ Unit =>
          Real.exp (t * (F x - ∫ y, F y ∂(standardGaussianMeasureOnEuclidean Unit)))) :=
      Real.continuous_exp.measurable.comp ((hFmeas.sub measurable_const).const_mul t)
    rw [integral_standardGaussianOnEuclidean_unit _ hmeasG, hmean]
  rw [← hmgf]
  exact product_standardGaussian_mgf_le F L hL hFlip t

theorem integral_le_inv_mul_log_integral_exp {f : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hint : Integrable f (gaussianReal 0 1))
    (hexp : Integrable (fun z => Real.exp (m * f z)) (gaussianReal 0 1)) :
    (∫ z, f z ∂(gaussianReal 0 1))
      ≤ (1 / m) * Real.log (∫ z, Real.exp (m * f z) ∂(gaussianReal 0 1)) := by
  have hlogint : Integrable (fun z => Real.log (Real.exp (m * f z))) (gaussianReal 0 1) := by
    refine (hint.const_mul m).congr ?_
    filter_upwards with z
    rw [Real.log_exp]
  have hJ := integral_log_le_log_integral (μ := gaussianReal 0 1)
      (W := fun z => Real.exp (m * f z)) (fun z => Real.exp_pos _) hexp hlogint
  have hLHS : (∫ z, Real.log (Real.exp (m * f z)) ∂(gaussianReal 0 1))
      = m * ∫ z, f z ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    show Real.log (Real.exp (m * f z)) = m * f z
    rw [Real.log_exp]
  rw [hLHS] at hJ
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
  exact hJ

theorem inv_mul_log_integral_exp_le {f : ℝ → ℝ} {L m : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hLip : LipschitzWith L.toNNReal f) (hmeas : Measurable f)
    (hexp : Integrable (fun z => Real.exp (m * f z)) (gaussianReal 0 1)) :
    (1 / m) * Real.log (∫ z, Real.exp (m * f z) ∂(gaussianReal 0 1))
      ≤ (∫ z, f z ∂(gaussianReal 0 1)) + m * L ^ 2 / 2 := by
  set M : ℝ := ∫ z, f z ∂(gaussianReal 0 1) with hM
  set I : ℝ := ∫ z, Real.exp (m * f z) ∂(gaussianReal 0 1) with hI
  have hIpos : 0 < I := by rw [hI]; exact integral_exp_pos hexp
  have hherbst := gaussianReal_mgf_le_of_lipschitz f L hL hLip hmeas m
  rw [← hM] at hherbst
  have hmgf : mgf (fun z : ℝ => f z - M) (gaussianReal 0 1) m = I * Real.exp (-(m * M)) := by
    have hcongr : (∫ z, Real.exp (m * (f z - M)) ∂(gaussianReal 0 1))
        = ∫ z, Real.exp (m * f z) * Real.exp (-(m * M)) ∂(gaussianReal 0 1) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by
        show Real.exp (m * (f z - M)) = Real.exp (m * f z) * Real.exp (-(m * M))
        rw [← Real.exp_add]; ring_nf)
    calc mgf (fun z : ℝ => f z - M) (gaussianReal 0 1) m
        = ∫ z, Real.exp (m * (f z - M)) ∂(gaussianReal 0 1) := rfl
      _ = ∫ z, Real.exp (m * f z) * Real.exp (-(m * M)) ∂(gaussianReal 0 1) := hcongr
      _ = I * Real.exp (-(m * M)) := by rw [integral_mul_const, ← hI]
  rw [hmgf] at hherbst

  have h1 : I ≤ Real.exp (L ^ 2 * m ^ 2 / 2 + m * M) := by
    have hmul := mul_le_mul_of_nonneg_right hherbst (Real.exp_pos (m * M)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      ← Real.exp_add] at hmul
    exact hmul
  have hlogI : Real.log I ≤ L ^ 2 * m ^ 2 / 2 + m * M :=
    (Real.log_le_iff_le_exp hIpos).2 h1
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hm]
  calc Real.log I ≤ L ^ 2 * m ^ 2 / 2 + m * M := hlogI
    _ = (M + m * L ^ 2 / 2) * m := by ring

end SKMB.SpinGlass
