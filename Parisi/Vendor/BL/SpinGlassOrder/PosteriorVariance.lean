-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.SpinGlassOrder.PosteriorHessian
public import Parisi.Vendor.BL.SpinGlassOrder.InverseHessianKLS

@[expose] public section

namespace SpinGlass

open MeasureTheory Set SpinGlass.Internal
open scoped BigOperators Classical ENNReal

noncomputable section

variable {S : Type} [Fintype S]

theorem twoReplicaPosterior_linearVariance_le (hBL : InverseHessianVariance)
    {n : ℕ} (sites : Fin n → Finset S) (v c : Fin n → ℝ) (η : Config S) :
    let μ := boltzmannLaw (twoReplicaPosteriorPotential sites v η)
    let f := fun g : Fin n → ℝ => ∑ i, c i * g i
    (∫ g, (f g) ^ 2 ∂μ) - (∫ g, f g ∂μ) ^ 2 ≤ dotProduct c c := by
  let V := twoReplicaPosteriorPotential sites v η
  let μ := boltzmannLaw V
  let f (g : Fin n → ℝ) := ∑ i, c i * g i
  let H (g : Fin n → ℝ) := coordinateHessian V g
  have : IsProbabilityMeasure μ := twoReplicaPosterior_isProbability sites v η
  have hF : ContDiff ℝ 1 f := by
    unfold f
    fun_prop
  have hGrad (g : Fin n → ℝ) : coordinateDerivative f g = c := by
    funext i
    unfold coordinateDerivative f
    simpa [finiteLinearScore, mul_comm] using
      (hasDerivAt_finiteLinearScore_coordinate (fun i (_ : Unit) => c i) g i () (g i)).deriv
  have hPD (g : Fin n → ℝ) : (H g).PosDef := coordinateHessian_twoReplicaPosteriorPotential_posDef sites v η g
  have hLower (g u : Fin n → ℝ) : dotProduct u u ≤ dotProduct u ((H g).mulVec u) :=
    dotProduct_le_posteriorHessian_mulVec sites v η g u
  have hInverse : Continuous (fun g => (H g)⁻¹) := by
    have hH : Continuous H := continuous_coordinateHessian_twoReplicaPosteriorPotential sites v η
    refine continuous_iff_continuousAt.2 fun g => ?_
    have hDet : (H g).det ≠ 0 :=
      isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (hPD g).isUnit)
    exact (continuousAt_matrix_inv (H g) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hDet)).comp hH.continuousAt
  have hEnergy (g : Fin n → ℝ) :
      inverseHessianEnergy V f g = dotProduct c ((H g)⁻¹.mulVec c) := by
    unfold inverseHessianEnergy
    rw [hGrad]
  have hEnergyBounds (g : Fin n → ℝ) :
      0 ≤ inverseHessianEnergy V f g ∧ inverseHessianEnergy V f g ≤ dotProduct c c := by
    rw [hEnergy]
    exact inverseMatrixEnergy_bounds (hPD g) (hLower g) c
  have hEnergyContinuous : Continuous (inverseHessianEnergy V f) := by
    rw [show inverseHessianEnergy V f = fun g => dotProduct c ((H g)⁻¹.mulVec c) from funext hEnergy]
    unfold dotProduct Matrix.mulVec
    fun_prop
  have hEnergyInt : Integrable (inverseHessianEnergy V f) μ := by
    apply Integrable.of_bound hEnergyContinuous.aestronglyMeasurable (dotProduct c c)
    apply ae_of_all
    intro g
    rw [Real.norm_eq_abs, abs_of_nonneg (hEnergyBounds g).1]
    exact (hEnergyBounds g).2
  obtain ⟨hZ, hZfin⟩ := twoReplicaPosterior_normalizer sites v η
  have hV : ContDiff ℝ 2 V :=
    (contDiff_twoReplicaPosteriorPotential sites v η).of_le le_top
  have hVar := hBL n V f hV hPD hZ hZfin hF
    (twoReplicaPosterior_memLp_linear sites v c η) hEnergyInt
  refine hVar.trans ?_
  calc
    _ ≤ ∫ _ : Fin n → ℝ, dotProduct c c ∂μ :=
      integral_mono hEnergyInt (integrable_const _) fun g => (hEnergyBounds g).2
    _ = _ := by simp

theorem twoReplicaPosterior_oddSquare_le_of_inverseHessianVariance (hBL : InverseHessianVariance)
    {n : ℕ} (sites : Fin n → Finset S) (v w : Fin n → ℝ) (η : Config S) :
    let y := fun g : Fin n → ℝ => ∑ i with spinMonomial sites i η = -1, w i * g i
    let W := fun g : Fin n → ℝ => twoReplicaPosteriorWeight sites v g η
    let μ := standardGaussianVector (Fin n)
    (∫ g, W g * (y g) ^ 2 ∂μ) ≤
      (∫ g, W g ∂μ) * (∑ i with spinMonomial sites i η = -1, (w i) ^ 2) := by
  let y (g : Fin n → ℝ) := ∑ i with spinMonomial sites i η = -1, w i * g i
  let c (i : Fin n) := if spinMonomial sites i η = -1 then w i else 0
  let W (g : Fin n → ℝ) := twoReplicaPosteriorWeight sites v g η
  let μ := standardGaussianVector (Fin n)
  let μPost := boltzmannLaw (twoReplicaPosteriorPotential sites v η)
  have hy (g : Fin n → ℝ) : (∑ i, c i * g i) = y g := by
    unfold y
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : spinMonomial sites i η = -1 <;> simp [c, hi]
  have hNorm : dotProduct c c = ∑ i with spinMonomial sites i η = -1, (w i) ^ 2 := by
    rw [dotProduct, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : spinMonomial sites i η = -1 <;> simp [c, hi, pow_two]
  have hMean : (∫ g, y g ∂μPost) = 0 := by
    unfold μPost
    rw [twoReplicaPosterior_integral, twoReplicaPosterior_oddLinear_integral_eq_zero, mul_zero]
  have hVar := twoReplicaPosterior_linearVariance_le hBL sites v c η
  dsimp only at hVar
  simp_rw [hy] at hVar
  change (∫ g, (y g) ^ 2 ∂μPost) - (∫ g, y g ∂μPost) ^ 2 ≤ dotProduct c c at hVar
  simp only [hMean, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at hVar
  unfold μPost at hVar
  rw [twoReplicaPosterior_integral, ENNReal.toReal_inv] at hVar
  let Z := ∫⁻ g, ENNReal.ofReal (W g) ∂μ
  obtain ⟨hZ, hZfin⟩ := twoReplicaPosterior_normalizer sites v η
  rw [twoReplicaPosterior_mass_eq] at hZ hZfin
  have hZpos : 0 < Z.toReal := ENNReal.toReal_pos hZ.ne' hZfin.ne
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal
    infer_instance
  have : IsProbabilityMeasure μ := by
    unfold μ standardGaussianVector
    infer_instance
  have hWint : Integrable W μ := by
    apply Integrable.of_bound ((continuous_monomialGibbsWeight sites v _).mul
      (continuous_monomialGibbsWeight sites v η)).aestronglyMeasurable 1
    apply ae_of_all
    intro g
    rw [Real.norm_eq_abs]
    change |twoReplicaPosteriorWeight sites v g η| ≤ 1
    rw [abs_of_nonneg (twoReplicaPosteriorWeight_pos sites v g η).le]
    exact twoReplicaPosteriorWeight_le_one sites v g η
  have hWpos (g : Fin n → ℝ) : 0 ≤ W g := (twoReplicaPosteriorWeight_pos sites v g η).le
  have hMass : Z.toReal = ∫ g, W g ∂μ := by
    unfold Z
    rw [← ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hWpos),
      ENNReal.toReal_ofReal (integral_nonneg hWpos)]
  change Z.toReal⁻¹ * (∫ g, W g * (y g) ^ 2 ∂μ) ≤ dotProduct c c at hVar
  have hDiv : (∫ g, W g * (y g) ^ 2 ∂μ) / Z.toReal ≤ dotProduct c c := by
    simpa only [div_eq_mul_inv, mul_comm] using hVar
  have hBound := (div_le_iff₀ hZpos).1 hDiv
  simpa only [hNorm, hMass, mul_comm] using hBound

theorem twoReplicaPosterior_oddSquare_le {n : ℕ} (sites : Fin n → Finset S)
    (v w : Fin n → ℝ) (η : Config S) :
    let y := fun g : Fin n → ℝ => ∑ i with spinMonomial sites i η = -1, w i * g i
    let W := fun g : Fin n → ℝ => twoReplicaPosteriorWeight sites v g η
    let μ := standardGaussianVector (Fin n)
    (∫ g, W g * (y g) ^ 2 ∂μ) ≤
      (∫ g, W g ∂μ) * (∑ i with spinMonomial sites i η = -1, (w i) ^ 2) :=
  twoReplicaPosterior_oddSquare_le_of_inverseHessianVariance
    inverseHessianVariance_from_kls sites v w η

end

end SpinGlass
