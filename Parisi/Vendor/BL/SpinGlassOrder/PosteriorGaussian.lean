-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.External
public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace SpinGlass

open MeasureTheory ProbabilityTheory Set SpinGlass.Internal
open scoped BigOperators Classical ENNReal

noncomputable section

def gaussianQuadratic {I : Type} [Fintype I] (g : I → ℝ) : ℝ :=
  ∑ i, (g i ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)))

private theorem gaussianPDFReal_standard (x : ℝ) :
    gaussianPDFReal 0 1 x = Real.exp (-(x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)))) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [show -(x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))) =
      -(x ^ 2) / 2 + -Real.log (Real.sqrt (2 * Real.pi)) by ring,
    Real.exp_add, Real.exp_neg (x := Real.log (Real.sqrt (2 * Real.pi))), Real.exp_log hs]
  simp [gaussianPDFReal_def, mul_comm]

private theorem gaussianQuadratic_density {I : Type} [Fintype I] (g : I → ℝ) :
    Real.exp (-gaussianQuadratic g) = ∏ i, gaussianPDFReal 0 1 (g i) := by
  unfold gaussianQuadratic
  simp only [gaussianPDFReal_standard, ← Real.exp_sum, Finset.sum_neg_distrib]

theorem standardGaussianVector_eq_withDensity {I : Type} [Fintype I] :
    standardGaussianVector I =
      volume.withDensity (fun g => ENNReal.ofReal (Real.exp (-gaussianQuadratic g))) := by
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal
    infer_instance
  unfold standardGaussianVector
  apply Measure.pi_eq
  intro s hs
  have hNonneg (g : I → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (g i) :=
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (g i)
  have hInt : Integrable (fun g : I → ℝ => ∏ i, gaussianPDFReal 0 1 (g i)) :=
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [gaussianQuadratic_density]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.restrict (ae_of_all _ hNonneg)]
  change ENNReal.ofReal (∫ g, ∏ i, gaussianPDFReal 0 1 (g i)
    ∂(Measure.pi (fun _ : I => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  apply Finset.prod_congr rfl
  intro i _
  rw [standardNormal, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).restrict
    (ae_of_all _ (gaussianPDFReal_nonneg 0 1))

variable {S I : Type} [Fintype S] [Fintype I]

def twoReplicaPosteriorPotential (sites : I → Finset S) (v : I → ℝ) (η : Config S) (g : I → ℝ) :
    ℝ :=
  gaussianQuadratic g - monomialExponent sites v g (fun _ => true) -
    monomialExponent sites v g η + 2 * Real.log (monomialPartition sites v g)

private theorem exp_neg_twoReplicaPosteriorPotential (sites : I → Finset S) (v g : I → ℝ)
    (η : Config S) :
    Real.exp (-twoReplicaPosteriorPotential sites v η g) =
      Real.exp (-gaussianQuadratic g) * twoReplicaPosteriorWeight sites v g η := by
  let h₁ := monomialExponent sites v g (fun _ => true)
  let h₂ := monomialExponent sites v g η
  let L := Real.log (monomialPartition sites v g)
  change Real.exp (-(gaussianQuadratic g - h₁ - h₂ + 2 * L)) =
    Real.exp (-gaussianQuadratic g) *
      (Real.exp h₁ / monomialPartition sites v g * (Real.exp h₂ / monomialPartition sites v g))
  rw [show -(gaussianQuadratic g - h₁ - h₂ + 2 * L) =
      -gaussianQuadratic g + ((h₁ + h₂) - 2 * L) by ring]
  rw [Real.exp_add, Real.exp_sub, Real.exp_add, two_mul, Real.exp_add, Real.exp_log
    (monomialPartition_pos sites v g), div_mul_div_comm]

theorem twoReplicaPosterior_withDensity (sites : I → Finset S) (v : I → ℝ) (η : Config S) :
    volume.withDensity (fun g => ENNReal.ofReal (Real.exp (-twoReplicaPosteriorPotential sites v η g))) =
      (standardGaussianVector I).withDensity
        (fun g => ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η)) := by
  rw [standardGaussianVector_eq_withDensity, ← withDensity_mul]
  · congr 1
    funext g
    rw [exp_neg_twoReplicaPosteriorPotential, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  · unfold gaussianQuadratic
    fun_prop
  · unfold twoReplicaPosteriorWeight
    exact ((continuous_monomialGibbsWeight sites v _).mul
      (continuous_monomialGibbsWeight sites v η)).measurable.ennreal_ofReal

theorem twoReplicaPosteriorWeight_pos (sites : I → Finset S) (v g : I → ℝ)
    (η : Config S) : 0 < twoReplicaPosteriorWeight sites v g η := by
  unfold twoReplicaPosteriorWeight monomialGibbsWeight
  exact mul_pos (div_pos (Real.exp_pos _) (monomialPartition_pos sites v g))
    (div_pos (Real.exp_pos _) (monomialPartition_pos sites v g))

theorem twoReplicaPosteriorWeight_le_one (sites : I → Finset S) (v g : I → ℝ)
    (η : Config S) : twoReplicaPosteriorWeight sites v g η ≤ 1 := by
  obtain ⟨_, h₁⟩ := monomialGibbsWeight_mem_Icc sites v g (fun _ => true)
  obtain ⟨h₂, h₂'⟩ := monomialGibbsWeight_mem_Icc sites v g η
  exact (mul_le_of_le_one_left h₂ h₁).trans h₂'

theorem twoReplicaPosterior_mass_eq (sites : I → Finset S) (v : I → ℝ) (η : Config S) :
    (∫⁻ g, ENNReal.ofReal (Real.exp (-twoReplicaPosteriorPotential sites v η g))) =
      ∫⁻ g, ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η) ∂standardGaussianVector I := by
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
    congrArg (fun μ : Measure (I → ℝ) => μ univ) (twoReplicaPosterior_withDensity sites v η)

theorem twoReplicaPosterior_normalizer (sites : I → Finset S) (v : I → ℝ) (η : Config S) :
    0 < (∫⁻ g, ENNReal.ofReal (Real.exp (-twoReplicaPosteriorPotential sites v η g))) ∧
      (∫⁻ g, ENNReal.ofReal (Real.exp (-twoReplicaPosteriorPotential sites v η g))) < ∞ := by
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal
    infer_instance
  have : IsProbabilityMeasure (standardGaussianVector I) := by
    unfold standardGaussianVector
    infer_instance
  let weight (g : I → ℝ) := ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η)
  rw [twoReplicaPosterior_mass_eq]
  have hMeas : Measurable weight :=
    ((continuous_monomialGibbsWeight sites v _).mul
      (continuous_monomialGibbsWeight sites v η)).measurable.ennreal_ofReal
  have hSupport : Function.support weight = univ := Set.eq_univ_of_forall fun g =>
    (ENNReal.ofReal_pos.2 (twoReplicaPosteriorWeight_pos sites v g η)).ne'
  have hBound (g : I → ℝ) : weight g ≤ 1 :=
    ENNReal.ofReal_le_one.2 (twoReplicaPosteriorWeight_le_one sites v g η)
  refine ⟨(lintegral_pos_iff_support hMeas).2 (by rw [hSupport, measure_univ]; exact zero_lt_one), ?_⟩
  have hInt : (∫⁻ g, weight g ∂standardGaussianVector I) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂standardGaussianVector I := lintegral_mono hBound
      _ = 1 := by simp
  exact hInt.trans_lt ENNReal.one_lt_top

theorem twoReplicaPosterior_boltzmannLaw {n : ℕ} (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) :
    boltzmannLaw (twoReplicaPosteriorPotential sites v η) =
      (∫⁻ g, ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η)
        ∂standardGaussianVector (Fin n))⁻¹ •
      (standardGaussianVector (Fin n)).withDensity
        (fun g => ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η)) := by
  unfold boltzmannLaw
  dsimp only
  rw [twoReplicaPosterior_withDensity, twoReplicaPosterior_mass_eq]

theorem twoReplicaPosterior_isProbability {n : ℕ} (sites : Fin n → Finset S)
    (v : Fin n → ℝ) (η : Config S) :
    IsProbabilityMeasure (boltzmannLaw (twoReplicaPosteriorPotential sites v η)) := by
  obtain ⟨hPos, hFin⟩ := twoReplicaPosterior_normalizer sites v η
  rw [twoReplicaPosterior_mass_eq] at hPos hFin
  constructor
  rw [twoReplicaPosterior_boltzmannLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, ENNReal.inv_mul_cancel hPos.ne' hFin.ne]

theorem twoReplicaPosterior_memLp_linear {n : ℕ} (sites : Fin n → Finset S)
    (v c : Fin n → ℝ) (η : Config S) :
    MemLp (fun g => ∑ i, c i * g i) 2
      (boltzmannLaw (twoReplicaPosteriorPotential sites v η)) := by
  let μ := standardGaussianVector (Fin n)
  let w (g : Fin n → ℝ) := ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η)
  let Z := ∫⁻ g, w g ∂μ
  have hPos := (twoReplicaPosterior_normalizer sites v η).1
  rw [twoReplicaPosterior_mass_eq] at hPos
  have hw : μ.withDensity w ≤ μ := by
    calc
      _ ≤ μ.withDensity 1 := withDensity_mono (ae_of_all _ fun g =>
        ENNReal.ofReal_le_one.2 (twoReplicaPosteriorWeight_le_one sites v g η))
      _ = μ := withDensity_one
  rw [twoReplicaPosterior_boltzmannLaw]
  change MemLp _ 2 (Z⁻¹ • μ.withDensity w)
  apply MemLp.mono_measure (μ := Z⁻¹ • μ) (by gcongr)
  exact (memLp_two_gaussianLinear c).smul_measure (ENNReal.inv_ne_top.2 hPos.ne')

theorem twoReplicaPosterior_integral {n : ℕ} (sites : Fin n → Finset S) (v : Fin n → ℝ)
    (η : Config S) (f : (Fin n → ℝ) → ℝ) :
    (∫ g, f g ∂boltzmannLaw (twoReplicaPosteriorPotential sites v η)) =
      ((∫⁻ g, ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η)
        ∂standardGaussianVector (Fin n))⁻¹).toReal *
        (∫ g, twoReplicaPosteriorWeight sites v g η * f g ∂standardGaussianVector (Fin n)) := by
  have hMeas : Measurable (fun g => ENNReal.ofReal (twoReplicaPosteriorWeight sites v g η)) :=
    ((continuous_monomialGibbsWeight sites v _).mul
      (continuous_monomialGibbsWeight sites v η)).measurable.ennreal_ofReal
  rw [twoReplicaPosterior_boltzmannLaw, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hMeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (twoReplicaPosteriorWeight_pos sites v _ η).le]

theorem contDiff_twoReplicaPosteriorPotential (sites : I → Finset S) (v : I → ℝ) (η : Config S) :
    ContDiff ℝ ⊤ (twoReplicaPosteriorPotential sites v η) := by
  have hZ : ContDiff ℝ ⊤ (monomialPartition sites v) := by
    unfold monomialPartition monomialExponent
    fun_prop
  have hLog : ContDiff ℝ ⊤ (fun g => Real.log (monomialPartition sites v g)) := hZ.log (fun g => (monomialPartition_pos sites v g).ne')
  have hQuadratic : ContDiff ℝ ⊤ (gaussianQuadratic (I := I)) := by
    unfold gaussianQuadratic
    fun_prop
  have hExponent (σ : Config S) : ContDiff ℝ ⊤ (fun g => monomialExponent sites v g σ) := by
    unfold monomialExponent
    fun_prop
  exact ((hQuadratic.sub (hExponent _)).sub (hExponent _)).add (contDiff_const.mul hLog)

theorem inverseMatrixEnergy_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hLower : ∀ u, dotProduct u u ≤ dotProduct u (A.mulVec u))
    (c : Fin n → ℝ) :
    0 ≤ dotProduct c (A⁻¹.mulVec c) ∧ dotProduct c (A⁻¹.mulVec c) ≤ dotProduct c c := by
  let u := A⁻¹.mulVec c
  have hu : A.mulVec u = c := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit),
      Matrix.one_mulVec]
  have hU := hLower u
  rw [hu, dotProduct_comm u c] at hU
  change 0 ≤ dotProduct c u ∧ dotProduct c u ≤ dotProduct c c
  constructor
  · refine le_trans ?_ hU
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  · have hSq : 0 ≤ ∑ i, (c i - u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hExpand :
        (∑ i, (c i - u i) ^ 2) = dotProduct c c - 2 * dotProduct c u + dotProduct u u := by
      unfold dotProduct
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hExpand] at hSq
    linarith

end

end SpinGlass
