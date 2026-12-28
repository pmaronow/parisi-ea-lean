-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.SpinGlassOrder.PosteriorVariance
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaVarianceAlgebra

@[expose] public section

open MeasureTheory ProbabilityTheory SpinGlass.Internal
open scoped BigOperators Classical ENNReal

namespace SpinGlass

noncomputable section

theorem expectedGibbsDirectionalVariance_le
    {n : ℕ} {S : Type} [Fintype S] (sites : Fin n → Finset S) (v w : Fin n → ℝ) :
    (∫ g, (∑ σ : Config S, monomialGibbsWeight sites v g σ *
      (∑ i, w i * g i * spinMonomial sites i σ) ^ 2) -
      (∑ σ : Config S, monomialGibbsWeight sites v g σ *
        (∑ i, w i * g i * spinMonomial sites i σ)) ^ 2 ∂standardGaussianVector (Fin n)) ≤
    ∑ i, (w i) ^ 2 * (1 - ∫ g, (meanSpinMonomial sites v g i) ^ 2 ∂standardGaussianVector (Fin n)) := by
  let μ := standardGaussianVector (Fin n)
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have : IsProbabilityMeasure μ := by unfold μ standardGaussianVector; infer_instance
  let W (g : Fin n → ℝ) (σ : Config S) := monomialGibbsWeight sites v g σ
  let Q (η : Config S) (g : Fin n → ℝ) := ∑ σ, W g σ * W g (spinProduct σ η)
  let R (η : Config S) (g : Fin n → ℝ) := twoReplicaPosteriorWeight sites v g η
  let c (η : Config S) (i : Fin n) := if spinMonomial sites i η = -1 then w i else 0
  let L (η : Config S) (g : Fin n → ℝ) := ∑ i, c η i * g i
  let A (η : Config S) := ∑ i with spinMonomial sites i η = -1, w i ^ 2
  let X (g : Fin n → ℝ) (σ : Config S) := ∑ i, w i * g i * spinMonomial sites i σ
  let P (η : Config S) (g : Fin n → ℝ) := ∑ σ, W g σ * W g (spinProduct σ η) *
    (L η (disorderSignChange sites g σ)) ^ 2
  have hL (η : Config S) (g : Fin n → ℝ) : L η g =
      ∑ i with spinMonomial sites i η = -1, w i * g i := by
    unfold L
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : spinMonomial sites i η = -1 <;> simp [c, hi]
  have hV (g : Fin n → ℝ) : (∑ σ, W g σ * (X g σ) ^ 2) - (∑ σ, W g σ * X g σ) ^ 2 =
      2 * ∑ η, P η g := by
    rw [monomialGibbsVariance_eq_half_pairSquare sites v g (X g), sum_replicas_eq_sum_overlap]
    simp_rw [show ∀ σ η, X g σ - X g (spinProduct σ η) =
        2 * L η (disorderSignChange sites g σ) from fun σ η ↦ by
      rw [hL]; exact replicaScore_sub_eq_two_mul sites w g σ η]
    unfold P
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    apply Finset.sum_congr rfl
    intro σ _
    ring
  have hWeightBound (σ τ : Config S) (g : Fin n → ℝ) :
      ‖W g σ * W g τ‖ ≤ 1 := by
    obtain ⟨hσ, hσ'⟩ := monomialGibbsWeight_mem_Icc sites v g σ
    obtain ⟨hτ, hτ'⟩ := monomialGibbsWeight_mem_Icc sites v g τ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hσ hτ)]
    exact (mul_le_of_le_one_left hτ hσ').trans hτ'
  have hWeightMeas (σ τ : Config S) : AEStronglyMeasurable (fun g ↦ W g σ * W g τ) μ :=
    ((continuous_monomialGibbsWeight sites v σ).mul
      (continuous_monomialGibbsWeight sites v τ)).aestronglyMeasurable
  have hQint (η : Config S) : Integrable (Q η) μ := by
    apply integrable_finsetSum
    intro σ _
    exact Integrable.of_bound (hWeightMeas σ (spinProduct σ η)) 1
      (ae_of_all _ (hWeightBound σ (spinProduct σ η)))
  have hPint (η : Config S) : Integrable (P η) μ := by
    have hLsq : Integrable (fun g ↦ (L η g) ^ 2) μ := by
      have h := (memLp_two_gaussianLinear (c η)).integrable_norm_rpow (by norm_num) (by simp)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, L, μ] using h
    apply integrable_finsetSum
    intro σ _
    have h := (disorderSignEquiv_measurePreserving sites σ).integrable_comp_of_integrable hLsq
    exact h.bdd_mul (c := 1) (hWeightMeas σ (spinProduct σ η))
      (ae_of_all _ (hWeightBound σ (spinProduct σ η)))
  have hP (η : Config S) : (∫ g, P η g ∂μ) = Fintype.card (Config S) * (∫ g, R η g * (L η g) ^ 2 ∂μ) :=
    twoReplicaSignChange_linearSquare sites v (c η) η
  have hQ (η : Config S) : (∫ g, Q η g ∂μ) = Fintype.card (Config S) * (∫ g, R η g ∂μ) := by
    have h := twoReplicaSignChange S (Fin n) sites v η (fun _ ↦ 1) continuous_const ⟨1, by simp⟩
    simpa only [mul_one, Q, R, μ, W] using h
  have hPA (η : Config S) : (∫ g, P η g ∂μ) ≤ (∫ g, Q η g ∂μ) * A η := by
    rw [hP, hQ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simp_rw [hL]
    exact twoReplicaPosterior_oddSquare_le sites v w η
  have hSwap (g : Fin n → ℝ) : (∑ η, Q η g * A η) =
      ∑ i, w i ^ 2 * ((1 - (meanSpinMonomial sites v g i) ^ 2) / 2) := by
    unfold A
    simp only [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← negativeOverlapMonomial_mass sites v g i, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro η _
    by_cases hη : spinMonomial sites i η = -1
    · simp only [ite_eq_left hη, Q, W]; ring
    · simp only [ite_eq_right hη, mul_zero]
  have hMeanSqInt (i : Fin n) :
      Integrable (fun g ↦ (meanSpinMonomial sites v g i) ^ 2) μ := by
    have hC : Continuous (fun g ↦ meanSpinMonomial sites v g i) := by
      unfold meanSpinMonomial
      exact continuous_finsetSum _ fun σ _ ↦ (continuous_monomialGibbsWeight sites v σ).mul continuous_const
    apply Integrable.of_bound (hC.pow 2).aestronglyMeasurable 1
    refine ae_of_all _ fun g ↦ ?_
    change ‖(meanSpinMonomial sites v g i) ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_meanSpinMonomial_le_one sites v g i) 2).trans_eq (by norm_num)
  change (∫ g, (∑ σ, W g σ * (X g σ) ^ 2) - (∑ σ, W g σ * X g σ) ^ 2 ∂μ) ≤ _
  simp_rw [hV]
  calc
    (∫ g, 2 * (∑ η, P η g) ∂μ) = 2 * ∑ η, ∫ g, P η g ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun η _ ↦ hPint η)]
    _ ≤ 2 * ∑ η, (∫ g, Q η g ∂μ) * A η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun η _ ↦ hPA η)) (by norm_num)
    _ = 2 * (∫ g, ∑ η, Q η g * A η ∂μ) := by
      rw [integral_finsetSum _ (fun η _ ↦ (hQint η).mul_const (A η))]
      simp only [integral_mul_const]
    _ = _ := by
      simp_rw [hSwap]
      have hSummand (i : Fin n) : Integrable
          (fun g ↦ w i ^ 2 * ((1 - (meanSpinMonomial sites v g i) ^ 2) / 2)) μ :=
        (((integrable_const (1 : ℝ)).sub (hMeanSqInt i)).div_const 2).const_mul (w i ^ 2)
      rw [integral_finsetSum _ (fun i _ ↦ hSummand i), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, integral_div, integral_sub (integrable_const _) (hMeanSqInt i),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring

end

end SpinGlass
