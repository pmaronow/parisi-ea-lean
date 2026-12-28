-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus

@[expose] public section

namespace SpinGlass

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

noncomputable section

section SpinAlgebra

variable {S I : Type}

theorem spin_spinProduct (σ η : Config S) (x : S) :
    spin (spinProduct σ η) x = spin σ x * spin η x := by
  cases hσ : σ x <;> cases hη : η x <;> norm_num [spinProduct, spin, hσ, hη]

theorem spinProduct_one (σ : Config S) : spinProduct σ (fun _ ↦ true) = σ := by
  funext x
  cases h : σ x <;> simp [spinProduct, h]

private theorem spinProduct_involutive (σ : Config S) : Function.Involutive (spinProduct σ) := by
  intro η
  funext x
  cases hσ : σ x <;> cases hη : η x <;> simp [spinProduct, hσ, hη]

theorem spinMonomial_spinProduct (sites : I → Finset S) (i : I) (σ η : Config S) :
    spinMonomial sites i (spinProduct σ η) = spinMonomial sites i σ * spinMonomial sites i η := by
  unfold spinMonomial
  simp only [spin_spinProduct, Finset.prod_mul_distrib]

end SpinAlgebra

section GaussianGauge

variable {S I : Type} [Fintype S] [Fintype I]

private local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private local instance : IsProbabilityMeasure (standardGaussianVector I) := by
  unfold standardGaussianVector
  infer_instance

def disorderSignEquiv (sites : I → Finset S) (σ : Config S) : (I → ℝ) ≃ᵐ (I → ℝ) := by
  let F (g : I → ℝ) := disorderSignChange sites g σ
  have hinv : Function.Involutive F := by
    intro g
    funext i
    simp only [F, disorderSignChange, mul_assoc, ← sq, spinMonomial_sq, mul_one]
  have hm : Measurable F := by
    apply measurable_pi_iff.2
    intro i
    change Measurable (fun g : I → ℝ ↦ g i * spinMonomial sites i σ)
    exact (measurable_pi_apply i).mul_const _
  exact ⟨⟨F, F, hinv, hinv⟩, hm, hm⟩

omit [Fintype S] in

theorem disorderSignEquiv_measurePreserving (sites : I → Finset S) (σ : Config S) :
    MeasurePreserving (disorderSignEquiv sites σ) (standardGaussianVector I) (standardGaussianVector I) := by
  change MeasurePreserving (fun (g : I → ℝ) i ↦ g i * spinMonomial sites i σ) _ _
  unfold standardGaussianVector
  refine measurePreserving_pi (fun _ : I ↦ standardNormal) (fun _ : I ↦ standardNormal)
    (f := fun i (z : ℝ) ↦ z * spinMonomial sites i σ) ?_
  intro i
  refine ⟨by fun_prop, ?_⟩
  rw [standardNormal, gaussianReal_map_mul_const, mul_zero, mul_one]
  congr 1
  exact Subtype.ext (spinMonomial_sq sites i σ)

omit [Fintype S] in
private theorem monomialExponent_signChange (sites : I → Finset S) (v g : I → ℝ)
    (σ η : Config S) :
    monomialExponent sites v (disorderSignChange sites g σ) η =
      monomialExponent sites v g (spinProduct σ η) := by
  unfold monomialExponent disorderSignChange
  simp only [spinMonomial_spinProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem monomialPartition_signChange (sites : I → Finset S) (v g : I → ℝ) (σ : Config S) :
    monomialPartition sites v (disorderSignChange sites g σ) = monomialPartition sites v g := by
  unfold monomialPartition
  simp only [monomialExponent_signChange]
  exact Fintype.sum_equiv (spinProduct_involutive σ).toPerm _ _ (fun _ ↦ rfl)

theorem monomialGibbsWeight_signChange (sites : I → Finset S) (v g : I → ℝ)
    (σ η : Config S) :
    monomialGibbsWeight sites v (disorderSignChange sites g σ) η =
      monomialGibbsWeight sites v g (spinProduct σ η) := by
  unfold monomialGibbsWeight
  rw [monomialExponent_signChange, monomialPartition_signChange]

theorem monomialGibbsWeight_mem_Icc (sites : I → Finset S) (v g : I → ℝ) (σ : Config S) :
    monomialGibbsWeight sites v g σ ∈ Icc (0 : ℝ) 1 := by
  have hp := monomialPartition_pos sites v g
  unfold monomialGibbsWeight
  refine ⟨div_nonneg (Real.exp_pos _).le hp.le, (div_le_one hp).2 ?_⟩
  exact Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ)

theorem continuous_monomialGibbsWeight (sites : I → Finset S) (v : I → ℝ) (σ : Config S) :
    Continuous (monomialGibbsWeight sites v · σ) := by
  unfold monomialGibbsWeight
  refine Continuous.div ?_ ?_ (fun g ↦ (monomialPartition_pos sites v g).ne')
  · unfold monomialExponent
    fun_prop
  · unfold monomialPartition monomialExponent
    fun_prop

theorem twoReplicaPosteriorWeight_signChange (sites : I → Finset S) (v g : I → ℝ) (η : Config S) :
    twoReplicaPosteriorWeight sites v (disorderSignChange sites g η) η =
      twoReplicaPosteriorWeight sites v g η := by
  have hs : spinProduct η η = fun _ ↦ true := by
    funext x
    simp [spinProduct]
  unfold twoReplicaPosteriorWeight
  rw [monomialGibbsWeight_signChange, monomialGibbsWeight_signChange, spinProduct_one, hs, mul_comm]

theorem twoReplicaPosterior_oddLinear_integral_eq_zero (sites : I → Finset S) (v w : I → ℝ)
    (η : Config S) :
    (∫ g, twoReplicaPosteriorWeight sites v g η *
      (∑ i with spinMonomial sites i η = -1, w i * g i) ∂standardGaussianVector I) = 0 := by
  let score (g : I → ℝ) := ∑ i with spinMonomial sites i η = -1, w i * g i
  let f (g : I → ℝ) := twoReplicaPosteriorWeight sites v g η * score g
  have hscore (g : I → ℝ) : score (disorderSignChange sites g η) = -score g := by
    unfold score
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [disorderSignChange, (Finset.mem_filter.1 hi).2]
    ring
  have hodd (g : I → ℝ) : f (disorderSignEquiv sites η g) = -f g := by
    change f (disorderSignChange sites g η) = -f g
    unfold f
    rw [twoReplicaPosteriorWeight_signChange, hscore, mul_neg]
  have h := (disorderSignEquiv_measurePreserving sites η).integral_comp' f
  have heq : (∫ g, f (disorderSignEquiv sites η g) ∂standardGaussianVector I) =
      -(∫ g, f g ∂standardGaussianVector I) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ hodd)
  change (∫ g, f g ∂standardGaussianVector I) = 0
  rw [heq] at h
  linarith

end GaussianGauge

theorem twoReplicaSignChange_integrable {S I : Type} [Fintype S] [Fintype I] (sites : I → Finset S) (v : I → ℝ)
    (η : Config S) (f : (I → ℝ) → ℝ)
    (hf : Integrable (fun g ↦ twoReplicaPosteriorWeight sites v g η * f g)
      (standardGaussianVector I)) :
    (∫ g, ∑ σ : Config S, monomialGibbsWeight sites v g σ *
      monomialGibbsWeight sites v g (spinProduct σ η) * f (disorderSignChange sites g σ)
      ∂standardGaussianVector I) =
    Fintype.card (Config S) *
      (∫ g, twoReplicaPosteriorWeight sites v g η * f g ∂standardGaussianVector I) := by
  let μ := standardGaussianVector I
  let H (g : I → ℝ) := twoReplicaPosteriorWeight sites v g η * f g
  have hIntegrable (σ : Config S) : Integrable (fun g ↦ H (disorderSignEquiv sites σ g)) μ :=
    (disorderSignEquiv_measurePreserving sites σ).integrable_comp_of_integrable hf
  have hterm (σ : Config S) (g : I → ℝ) :
      monomialGibbsWeight sites v g σ * monomialGibbsWeight sites v g (spinProduct σ η) *
        f (disorderSignChange sites g σ) = H (disorderSignEquiv sites σ g) := by
    change _ = H (disorderSignChange sites g σ)
    unfold H twoReplicaPosteriorWeight
    rw [monomialGibbsWeight_signChange, monomialGibbsWeight_signChange, spinProduct_one]
  calc
    _ = ∫ g, ∑ σ : Config S, H (disorderSignEquiv sites σ g) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun g ↦ Finset.sum_congr rfl (fun σ _ ↦ hterm σ g)
    _ = ∑ σ : Config S, ∫ g, H (disorderSignEquiv sites σ g) ∂μ :=
      integral_finsetSum _ (fun σ _ ↦ hIntegrable σ)
    _ = ∑ _ : Config S, ∫ g, H g ∂μ := Finset.sum_congr rfl (fun σ _ ↦
      (disorderSignEquiv_measurePreserving sites σ).integral_comp' H)
    _ = _ := by simp [nsmul_eq_mul, μ, H]

theorem twoReplicaSignChange : TwoReplicaSignChange := by
  intro S I _ _ sites v η f hf hfB
  obtain ⟨C, hC⟩ := hfB
  let μ := standardGaussianVector I
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have : IsProbabilityMeasure μ := by dsimp [μ, standardGaussianVector]; infer_instance
  let H (g : I → ℝ) := twoReplicaPosteriorWeight sites v g η * f g
  have hHcont : Continuous H := by
    unfold H twoReplicaPosteriorWeight
    exact ((continuous_monomialGibbsWeight sites v _).mul
      (continuous_monomialGibbsWeight sites v _)).mul hf
  have hHbound (g : I → ℝ) : ‖H g‖ ≤ C := by
    obtain ⟨h₁, h₁'⟩ := monomialGibbsWeight_mem_Icc sites v g (fun _ ↦ true)
    obtain ⟨h₂, h₂'⟩ := monomialGibbsWeight_mem_Icc sites v g η
    unfold H twoReplicaPosteriorWeight
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
    have hp : monomialGibbsWeight sites v g (fun _ ↦ true) * monomialGibbsWeight sites v g η ≤ 1 :=
      (mul_le_of_le_one_left h₂ h₁').trans h₂'
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (hC g)
  exact twoReplicaSignChange_integrable sites v η f
    (Integrable.of_bound hHcont.aestronglyMeasurable C (ae_of_all _ hHbound))

section PosteriorSecondMoment

variable {S I : Type} [Fintype S] [Fintype I]

theorem memLp_two_gaussianLinear (c : I → ℝ) :
    MemLp (fun g : I → ℝ ↦ ∑ i, c i * g i) 2 (standardGaussianVector I) := by
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal
    infer_instance
  refine memLp_finsetSum Finset.univ ?_
  intro i _
  have hEval : MeasurePreserving (fun g : I → ℝ ↦ g i) (standardGaussianVector I) standardNormal :=
    measurePreserving_eval (μ := fun _ : I ↦ standardNormal) i
  have h : MemLp (fun z : ℝ ↦ z) 2 standardNormal := by
    change MemLp id 2 (gaussianReal 0 1)
    exact memLp_id_gaussianReal 2
  exact (h.comp_measurePreserving hEval).const_mul (c i)

private theorem integrable_gaussianLinearSquare (c : I → ℝ) :
    Integrable (fun g : I → ℝ ↦ (∑ i, c i * g i) ^ 2) (standardGaussianVector I) := by
  have h := (memLp_two_gaussianLinear c).integrable_norm_rpow (by norm_num) (by simp)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

omit [Fintype S] in

theorem replicaScore_sub_eq_two_mul (sites : I → Finset S) (w g : I → ℝ) (σ η : Config S) :
    (∑ i, w i * g i * spinMonomial sites i σ) -
      (∑ i, w i * g i * spinMonomial sites i (spinProduct σ η)) =
      2 * (∑ i with spinMonomial sites i η = -1,
        w i * disorderSignChange sites g σ i) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [spinMonomial_spinProduct, disorderSignChange]
  by_cases h : spinMonomial sites i η = -1
  · rw [ite_eq_left h, h]
    ring
  · have hs := spinMonomial_sq sites i η
    have hpos : spinMonomial sites i η = 1 := (sq_eq_one_iff.mp hs).resolve_right h
    rw [ite_eq_right h, hpos, mul_one, sub_self]

theorem twoReplicaSignChange_linearSquare (sites : I → Finset S) (v c : I → ℝ)
    (η : Config S) :
    (∫ g, ∑ σ : Config S, monomialGibbsWeight sites v g σ *
      monomialGibbsWeight sites v g (spinProduct σ η) *
      (∑ i, c i * disorderSignChange sites g σ i) ^ 2 ∂standardGaussianVector I) =
    Fintype.card (Config S) *
      (∫ g, twoReplicaPosteriorWeight sites v g η * (∑ i, c i * g i) ^ 2
        ∂standardGaussianVector I) := by
  refine twoReplicaSignChange_integrable sites v η (fun g ↦ (∑ i, c i * g i) ^ 2) ?_
  refine (integrable_gaussianLinearSquare c).bdd_mul (c := 1) ?_ ?_
  · exact ((continuous_monomialGibbsWeight sites v _).mul
      (continuous_monomialGibbsWeight sites v η)).aestronglyMeasurable
  · refine ae_of_all _ fun g ↦ ?_
    obtain ⟨h₁, h₁'⟩ := monomialGibbsWeight_mem_Icc sites v g (fun _ ↦ true)
    obtain ⟨h₂, h₂'⟩ := monomialGibbsWeight_mem_Icc sites v g η
    rw [twoReplicaPosteriorWeight, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂)]
    exact (mul_le_of_le_one_left h₂ h₁').trans h₂'

end PosteriorSecondMoment

end

end SpinGlass
