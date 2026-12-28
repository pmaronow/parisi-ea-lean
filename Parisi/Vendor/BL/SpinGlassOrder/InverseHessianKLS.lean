-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.External
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Parisi.Vendor.BL.FunctionalInequalities.Analysis.BakryEmery.Hessian.Coordinates
public import Parisi.Vendor.BL.FunctionalInequalities.Analysis.BakryEmery.MongeAmpere
public import Parisi.Vendor.BL.FunctionalInequalities.KLS.LogConcave.BrascampLieb
public import Parisi.Vendor.BL.FunctionalInequalities.KLS.LogConcave.Density.Tilted

@[expose] public section

namespace SpinGlass.Internal

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem hasDerivAt_update_coord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun a : ℝ => Function.update x i a) (Pi.single i 1) (x i) := by
  let dir : Fin n → ℝ := Pi.single i (1 : ℝ)
  have hfun : (fun a : ℝ => Function.update x i a) =
      fun a => x + (a - x i) • dir := by
    funext a j
    by_cases hij : j = i
    · subst j
      simp [dir]
    · simp [dir, Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  rw [hfun]
  simpa [dir] using ((((hasDerivAt_id (x i)).sub_const (x i)).smul_const dir).const_add x)

open FunctionalInequalities.Analysis.BakryEmery
open FunctionalInequalities.Probability.Stein
open scoped BigOperators RealInnerProductSpace

private def rawCoordinates (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

private theorem rawCoordinates_basisFun {n : ℕ} (i : Fin n) :
    rawCoordinates n (EuclideanSpace.basisFun (Fin n) ℝ i) = Pi.single i 1 := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

private theorem coordinateDerivative_euclidean {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : Fin n → ℝ} (hG : DifferentiableAt ℝ G ((rawCoordinates n).symm x)) (i : Fin n) :
    coordinateDerivative (fun y => G ((rawCoordinates n).symm y)) x i =
      fderiv ℝ G ((rawCoordinates n).symm x) (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let e := rawCoordinates n
  have hb : e.symm (Pi.single i 1) = EuclideanSpace.basisFun (Fin n) ℝ i := by
    rw [← rawCoordinates_basisFun i]
    exact e.symm_apply_apply _
  have hpath : HasDerivAt (fun a : ℝ => e.symm (Function.update x i a))
      (EuclideanSpace.basisFun (Fin n) ℝ i) (x i) := by
    have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (x i)
      (hasDerivAt_update_coord x i)
    change HasDerivAt (fun a : ℝ => e.symm (Function.update x i a))
      (e.symm (Pi.single i 1)) (x i) at h
    rwa [hb] at h
  have heq : e.symm x = e.symm (Function.update x i (x i)) := by rw [Function.update_eq_self]
  exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq (x i) hpath heq).deriv

private theorem coordinateHessian_eq_klsHessian {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (hV : ContDiff ℝ 2 V) (x : EuclideanSpace ℝ (Fin n)) :
    coordinateHessian V (rawCoordinates n x) = hessianMatrix (fun y => V (rawCoordinates n y)) x := by
  let e := rawCoordinates n
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun y => V (e y)
  have hU : ContDiff ℝ 2 U := hV.comp e.contDiff
  ext i j
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hfirst : (fun y => coordinateDerivative V y i) = fun y => fderiv ℝ U (e.symm y) (b i) := by
    funext y
    simpa only [U, e, b, ContinuousLinearEquiv.apply_symm_apply] using
      coordinateDerivative_euclidean (G := U) (x := y) ((hU.differentiable (by norm_num)) _) i
  change coordinateDerivative (fun y => coordinateDerivative V y i) (e x) j =
    bilinearIteratedFDerivTwo ℝ U x (b i) (b j)
  rw [hfirst, bilinearIteratedFDerivTwo_symm hU x (b i) (b j),
    bilinearIteratedFDerivTwo_eq_fderiv_apply hU]
  simpa only [e, b, ContinuousLinearEquiv.symm_apply_apply] using coordinateDerivative_euclidean
    (x := e x) ((differentiable_fderiv_apply hU (b i)) _) j

private theorem coordinateDerivative_eq_klsGradient {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordinateDerivative f (rawCoordinates n x) i =
      gradient (fun y => f (rawCoordinates n y)) x i := by
  let e := rawCoordinates n
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f (e y)
  have hg : ContDiff ℝ 1 g := hf.comp e.contDiff
  have hd := coordinateDerivative_euclidean (G := g) (x := e x)
    ((hg.differentiable one_ne_zero) _) i
  calc
    coordinateDerivative f (e x) i = fderiv ℝ g x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      simpa only [g, e, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] using hd
    _ = gradient g x i := inner_gradient_left.symm.trans (EuclideanSpace.inner_basisFun_real _ _ _)

private theorem positive_euclideanHessian_of_coordinate {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (hV : ContDiff ℝ 2 V) (hPD : ∀ y, (coordinateHessian V y).PosDef)
    (x z : EuclideanSpace ℝ (Fin n)) (hz : z ≠ 0) :
    0 < bilinearIteratedFDerivTwo ℝ (fun y => V (rawCoordinates n y)) x z z := by
  have h := hPD (rawCoordinates n x)
  rw [coordinateHessian_eq_klsHessian hV x] at h
  exact FunctionalInequalities.Analysis.bilinearIteratedFDerivTwo_pos_of_hessianMatrix_posDef h z hz

private theorem convex_of_euclideanHessian_positive {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 2 U)
    (hPD : ∀ x v, v ≠ 0 → 0 < bilinearIteratedFDerivTwo ℝ U x v v) :
    ConvexOn ℝ univ U := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let v := y - x
  let line : ℝ → EuclideanSpace ℝ (Fin n) := fun s => x + s • v
  let g : ℝ → ℝ := fun s => U (line s)
  let g₁ : ℝ → ℝ := fun s => fderiv ℝ U (line s) v
  let g₂ : ℝ → ℝ := fun s => bilinearIteratedFDerivTwo ℝ U (line s) v v
  have hline (s : ℝ) : HasDerivAt line v s := by
    simpa [line] using ((hasDerivAt_id s).smul_const v).const_add x
  have h₁ (s : ℝ) : HasDerivAt g (g₁ s) s :=
    ((hU.differentiable (by norm_num) (line s)).hasFDerivAt.comp_hasDerivAt s (hline s))
  have h₂ (s : ℝ) : HasDerivAt g₁ (g₂ s) s := by
    dsimp only [g₂]
    rw [bilinearIteratedFDerivTwo_eq_fderiv_apply hU]
    exact ((differentiable_fderiv_apply hU v (line s)).hasFDerivAt.comp_hasDerivAt s (hline s))
  have hg₂ (s : ℝ) : 0 ≤ g₂ s := by
    by_cases hz : v = 0
    · simp [g₂, hz]
    · exact (hPD (line s) v hz).le
  have hconv : ConvexOn ℝ univ g := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun s _ => (h₁ s).continuousAt.continuousWithinAt)
    (fun s _ => (h₁ s).hasDerivWithinAt)
    (fun s _ => (h₂ s).hasDerivWithinAt)
    (fun s _ => hg₂ s)
  have hg := hconv.2 (x := (0 : ℝ)) (y := 1) (mem_univ _) (mem_univ _) ha hb hab
  have he₀ : line 0 = x := by simp [line]
  have he₁ : line 1 = y := by simp [line, v]
  have he : line b = a • x + b • y := by
    calc
      line b = x + (b • y - b • x) := by simp [line, v, smul_sub]
      _ = (x - b • x) + b • y := by abel
      _ = (1 - b) • x + b • y := by rw [sub_smul, one_smul]
      _ = _ := by rw [show 1 - b = a by linarith]
  simpa only [g, smul_eq_mul, mul_zero, mul_one, zero_add, he₀, he₁, he] using hg

private theorem inverseHessianEnergy_euclidean {n : ℕ} {V f : (Fin n → ℝ) → ℝ}
    (hV : ContDiff ℝ 2 V) (hPD : ∀ y, (coordinateHessian V y).PosDef)
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) :
    inverseHessianEnergy V f (rawCoordinates n x) =
      ⟪gradient (fun y => f (rawCoordinates n y)) x,
        Ring.inverse (hessianOperator (fun y => V (rawCoordinates n y)) x)
          (gradient (fun y => f (rawCoordinates n y)) x)⟫ := by
  let e := rawCoordinates n
  let U := fun y : EuclideanSpace ℝ (Fin n) => V (e y)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let grad := gradient (fun y => f (e y)) x
  let T := Ring.inverse (hessianOperator U x)
  have hU : ContDiff ℝ 2 U := hV.comp e.contDiff
  have hMat : coordinateHessian V (e x) = hessianMatrixIn U b x :=
    coordinateHessian_eq_klsHessian hV x
  have hg : (fun i => coordinateDerivative f (e x) i) = fun i => grad i :=
    funext (coordinateDerivative_eq_klsGradient hf x)
  have hact (i : Fin n) : (T grad) i = ∑ j, inverseHessianEntry U b x i j * grad j := by
    have hrepr : (∑ j, grad j • b j) = grad := b.sum_repr grad
    calc
      (T grad) i = ⟪b i, T grad⟫ := by rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
      _ = ⟪b i, T (∑ j, grad j • b j)⟫ := by rw [hrepr]
      _ = ∑ j, inverseHessianEntry U b x i j * grad j := by
        simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, inverseHessianEntry,
          FunctionalInequalities.Analysis.operatorEntry, T]
        apply Finset.sum_congr rfl
        intro j _
        ac_rfl
  change dotProduct (fun i => coordinateDerivative f (e x) i)
    (Matrix.mulVec (coordinateHessian V (e x))⁻¹ (fun i => coordinateDerivative f (e x) i)) =
      ⟪grad, T grad⟫
  rw [hg, hMat, inv_hessianMatrixIn b hU x (positive_euclideanHessian_of_coordinate hV hPD x)]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, ← hact, PiLp.inner_apply, Real.inner_apply]

private theorem boltzmannLaw_eq_volume_tilted {n : ℕ} (V : (Fin n → ℝ) → ℝ) (hV : Continuous V)
    (hZ : (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) < ∞) :
    boltzmannLaw V = (volume : Measure (Fin n → ℝ)).tilted (fun x => -V x) := by
  let v : (Fin n → ℝ) → ℝ := fun x => Real.exp (-V x)
  let ρ := fun x => ENNReal.ofReal (v x)
  have hv : Continuous v := Real.continuous_exp.comp hV.neg
  have hρ : Measurable ρ := hv.measurable.ennreal_ofReal
  have hI : Integrable v := ⟨hv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr hZ⟩
  have hnorm : ENNReal.ofReal (∫ x, v x) = ∫⁻ x, ρ x :=
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x => (Real.exp_pos _).le)
  have hpos : 0 < ∫ x, v x := integral_exp_pos hI
  rw [boltzmannLaw, Measure.tilted]
  change (∫⁻ x, ρ x)⁻¹ • (volume : Measure (Fin n → ℝ)).withDensity ρ =
    volume.withDensity (fun x => ENNReal.ofReal (v x / ∫ y, v y))
  rw [← withDensity_smul _ hρ, ← hnorm]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpos]

private theorem map_boltzmannLaw_euclidean {n : ℕ} (V : (Fin n → ℝ) → ℝ) (hV : Continuous V)
    (hZ : (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) < ∞) :
    (boltzmannLaw V).map (rawCoordinates n).symm =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).tilted (fun x => -V (rawCoordinates n x)) := by
  let e := rawCoordinates n
  have hfor : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin n)
  have hback : MeasurePreserving e.symm := PiLp.volume_preserving_toLp (Fin n)
  have hI : (∫ x, Real.exp (-V (e x))) = ∫ x, Real.exp (-V x) :=
    hfor.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x => Real.exp (-V x))
  rw [boltzmannLaw_eq_volume_tilted V hV hZ]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply e.symm.continuous.measurable hA,
    tilted_apply' _ _ (e.symm.continuous.measurable hA),
    tilted_apply' _ _ hA]
  rw [hI]
  let density := fun y : EuclideanSpace ℝ (Fin n) =>
    ENNReal.ofReal (Real.exp (-V (e y)) / (∫ x, Real.exp (-V x)))
  refine (lintegral_congr_ae ?_).trans
    (hback.setLIntegral_comp_preimage_emb e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      density A)
  filter_upwards with x
  simp only [density, e.apply_symm_apply]

theorem inverseHessianVariance_from_kls : InverseHessianVariance := by
  intro n V f hV hPD _ hZ hf hf₂ henergy
  let e := rawCoordinates n
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun y => V (e y)
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f (e y)
  let μ := boltzmannLaw V
  let μE := μ.map e.symm
  let em := e.symm.toHomeomorph.toMeasurableEquiv
  have hU : ContDiff ℝ 2 U := hV.comp e.contDiff
  have hF : ContDiff ℝ 1 F := hf.comp e.contDiff
  have hUpos := positive_euclideanHessian_of_coordinate hV hPD
  have hTilt : μE = (volume : Measure (EuclideanSpace ℝ (Fin n))).tilted (-U) :=
    map_boltzmannLaw_euclidean V hV.continuous hZ
  have hExp : Integrable (fun x => Real.exp (-V x)) := by
    refine ⟨(Real.continuous_exp.comp hV.continuous.neg).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr hZ
  have hμ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (boltzmannLaw V)
    rw [boltzmannLaw_eq_volume_tilted V hV.continuous hZ]
    exact isProbabilityMeasure_tilted hExp
  have hμE : IsProbabilityMeasure μE := (Measure.isProbabilityMeasure_map_iff
    (f := e.symm) e.symm.continuous.measurable.aemeasurable).2 hμ
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μE, hμE⟩
  have hν : FunctionalInequalities.KLS.LogConcave ν :=
    FunctionalInequalities.KLS.LogConcave.logConcave_of_eq_tilted (ν := ν) hTilt
      hU.continuous (convex_of_euclideanHessian_positive hU hUpos)
  have hFE : MemLp F 2 μE := by
    apply em.memLp_map_measure_iff.2
    change MemLp (fun x => F (e.symm x)) 2 μ
    simpa only [F, e.apply_symm_apply] using hf₂
  let Eenergy : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    ⟪gradient F y, Ring.inverse (hessianOperator U y) (gradient F y)⟫
  have hEE (y) : Eenergy y = inverseHessianEnergy V f (e y) :=
    (inverseHessianEnergy_euclidean hV hPD hf y).symm
  have hEEint : Integrable Eenergy μE := by
    apply em.measurableEmbedding.integrable_map_iff.2
    change Integrable (fun x => Eenergy (e.symm x)) μ
    simpa only [hEE, e.apply_symm_apply] using henergy
  have hI (g : EuclideanSpace ℝ (Fin n) → ℝ) : (∫ y, g y ∂μE) = ∫ x, g (e.symm x) ∂μ :=
    em.measurableEmbedding.integral_map g
  have h := FunctionalInequalities.KLS.LogConcave.scalar_brascamp_lieb_finite_energy
    (ν := ν) volume hν hTilt hU hUpos hF hFE hEEint
  change ProbabilityTheory.variance F μE ≤ ∫ y, Eenergy y ∂μE at h
  rw [ProbabilityTheory.variance_eq_sub hFE] at h
  change (∫ y, F y ^ 2 ∂μE) - (∫ y, F y ∂μE) ^ 2 ≤ ∫ y, Eenergy y ∂μE at h
  rw [hI, hI, hI] at h
  simpa only [F, hEE, e.apply_symm_apply] using h

end
end SpinGlass.Internal
