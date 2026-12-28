-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.GridData
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK047

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical Topology

noncomputable section

instance isProbabilityMeasure_standardGaussianVector (I : Type) [Fintype I] :
    IsProbabilityMeasure (standardGaussianVector I) := by
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal
    infer_instance
  unfold standardGaussianVector
  infer_instance

section Standardization

variable {V : Type} [Fintype V]

abbrev jointVariance (M : Bond V → ℝ) (γ : ℝ) : Bond V ⊕ V → ℝ :=
  Sum.elim M (fun _ ↦ γ)

def scaleDisorder (M : Bond V → ℝ) (γ : ℝ) (g : Bond V ⊕ V → ℝ) : Disorder V :=
  fun i ↦ Real.sqrt (jointVariance M γ i) * g i

omit [Fintype V] in
theorem continuous_scaleDisorder (M : Bond V → ℝ) (γ : ℝ) :
    Continuous (scaleDisorder M γ) := by
  unfold scaleDisorder
  fun_prop

theorem scaleDisorder_map (M : Bond V → ℝ) (γ : ℝ) (hM : ∀ e, 0 ≤ M e) (hγ : 0 ≤ γ) :
    (standardGaussianVector (Bond V ⊕ V)).map (scaleDisorder M γ) = gridDisorderLaw M γ := by
  have hv : ∀ i, 0 ≤ jointVariance M γ i := by
    intro i
    cases i with
    | inl e => exact hM e
    | inr x => exact hγ
  have hpres := standardGaussianScale_preserving (jointVariance M γ) hv
  exact hpres.map_eq

theorem integral_gridDisorderLaw (M : Bond V → ℝ) (γ : ℝ) (hM : ∀ e, 0 ≤ M e) (hγ : 0 ≤ γ)
    (F : Disorder V → ℝ) (hF : Continuous F) :
    ∫ ω, F ω ∂gridDisorderLaw M γ =
      ∫ g, F (scaleDisorder M γ g) ∂standardGaussianVector (Bond V ⊕ V) := by
  rw [← scaleDisorder_map M γ hM hγ,
    integral_map (continuous_scaleDisorder M γ).measurable.aemeasurable hF.aestronglyMeasurable]

instance isProbabilityMeasure_gridDisorderLaw {V : Type} [Fintype V] (M : Bond V → ℝ) (γ : ℝ) :
    IsProbabilityMeasure (gridDisorderLaw M γ) := by
  unfold gridDisorderLaw
  infer_instance

theorem integrable_norm_standard (hMoment : SpinGlass.BP.GK.GaussianExponentialMoment)
    (I : Type) [Fintype I] :
    Integrable (fun g : I → ℝ ↦ ‖g‖) (standardGaussianVector I) := by
  refine Integrable.mono' (hMoment I 1) continuous_norm.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  show ‖‖g‖‖ ≤ Real.exp (1 * ‖g‖)
  rw [Real.norm_of_nonneg (norm_nonneg _), one_mul]
  linarith [Real.add_one_le_exp ‖g‖]

theorem norm_scaleDisorder_le (M : Bond V → ℝ) (γ : ℝ) (g : Bond V ⊕ V → ℝ) :
    ‖scaleDisorder M γ g‖ ≤ (∑ i, Real.sqrt (jointVariance M γ i)) * ‖g‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _) (norm_nonneg _))).2 fun i ↦ ?_
  show ‖Real.sqrt (jointVariance M γ i) * g i‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs : Real.sqrt (jointVariance M γ i) ≤ ∑ j, Real.sqrt (jointVariance M γ j) :=
    Finset.single_le_sum (f := fun j ↦ Real.sqrt (jointVariance M γ j))
      (fun j _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ i)
  exact mul_le_mul hs (norm_le_pi_norm g i) (norm_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _)

theorem integrable_norm_gridDisorderLaw (hMoment : SpinGlass.BP.GK.GaussianExponentialMoment)
    (M : Bond V → ℝ) (γ : ℝ) (hM : ∀ e, 0 ≤ M e) (hγ : 0 ≤ γ) :
    Integrable (fun ω : Disorder V ↦ ‖ω‖) (gridDisorderLaw M γ) := by
  rw [← scaleDisorder_map M γ hM hγ,
    integrable_map_measure continuous_norm.aestronglyMeasurable
      (continuous_scaleDisorder M γ).measurable.aemeasurable]
  exact Integrable.mono'
    ((integrable_norm_standard hMoment (Bond V ⊕ V)).const_mul
      (∑ i, Real.sqrt (jointVariance M γ i)))
    (continuous_norm.comp (continuous_scaleDisorder M γ)).aestronglyMeasurable
    (ae_of_all _ fun g ↦ by
      show ‖‖scaleDisorder M γ g‖‖ ≤ _
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_scaleDisorder_le M γ g)

theorem norm_disorderCoeff_le (ω : Disorder V) :
    ‖((fun e : Bond V ↦ ω (Sum.inl e)), fieldValue ω)‖ ≤ ‖ω‖ := by
  rw [Prod.norm_def]
  exact max_le
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e ↦ norm_le_pi_norm ω (Sum.inl e))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ norm_le_pi_norm ω (Sum.inr i))

omit [Fintype V] in
theorem continuous_disorderCoeff :
    Continuous (fun ω : Disorder V ↦ ((fun e : Bond V ↦ ω (Sum.inl e)), fieldValue ω)) :=
  (continuous_pi fun e ↦ continuous_apply (Sum.inl e)).prodMk
    (continuous_pi fun i ↦ continuous_apply (Sum.inr i))

end Standardization

section Regularity

variable {V : Type} [Fintype V]

theorem continuous_slice {ν : OrderParameter} {levels : List ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hU : ContinuousOn (fun z : ℝ × ((Bond V → ℝ) × (V → ℝ)) ↦
      finiteGridValue z.2.1 z.1 ν levels z.2.2) (Ici 0 ×ˢ univ)) :
    Continuous (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ finiteGridValue bx.1 c ν levels bx.2) :=
  hU.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hc, mem_univ _⟩

def standardCoeff (v : SpinGlass.BP.GRID0.Variances V) (g : Bond V ⊕ V → ℝ) :
    (Bond V → ℝ) × (V → ℝ) :=
  ((fun e ↦ Real.sqrt (v.1 e) * g (Sum.inl e)), (fun i ↦ Real.sqrt v.2.2 * g (Sum.inr i)))

omit [Fintype V] in
theorem continuous_standardCoeff_variances (g : Bond V ⊕ V → ℝ) :
    Continuous (fun v : SpinGlass.BP.GRID0.Variances V ↦ standardCoeff v g) := by
  unfold standardCoeff
  fun_prop

omit [Fintype V] in
theorem continuous_standardCoeff_disorder (v : SpinGlass.BP.GRID0.Variances V) :
    Continuous (fun g : Bond V ⊕ V → ℝ ↦ standardCoeff v g) := by
  unfold standardCoeff
  fun_prop

theorem abs_bond_le_norm (v : SpinGlass.BP.GRID0.Variances V) (e : Bond V) :
    |v.1 e| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm v.1 e).trans (norm_fst_le v)

theorem abs_snd_fst_le_norm (v : SpinGlass.BP.GRID0.Variances V) :
    |v.2.1| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le v.2).trans (norm_snd_le v)

theorem abs_snd_snd_le_norm (v : SpinGlass.BP.GRID0.Variances V) :
    |v.2.2| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le v.2).trans (norm_snd_le v)

theorem norm_standardCoeff_le {v : SpinGlass.BP.GRID0.Variances V} {R : ℝ} (hR : ‖v‖ < R)
    (g : Bond V ⊕ V → ℝ) :
    ‖standardCoeff v g‖ ≤ Real.sqrt R * ‖g‖ := by
  have hsR : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (mul_nonneg hsR (norm_nonneg _))).2 fun e ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (mul_nonneg hsR (norm_nonneg _))).2 fun i ↦ ?_)
  · show ‖Real.sqrt (v.1 e) * g (Sum.inl e)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans
      ((abs_bond_le_norm v e).trans hR.le))) (norm_le_pi_norm g _) (norm_nonneg _) hsR
  · show ‖Real.sqrt v.2.2 * g (Sum.inr i)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans
      ((abs_snd_snd_le_norm v).trans hR.le))) (norm_le_pi_norm g _) (norm_nonneg _) hsR

end Regularity

section EnergyContinuity

variable {V : Type} [Fintype V]

theorem continuousOn_finiteGridTrial (hMoment : SpinGlass.BP.GK.GaussianExponentialMoment)
    (ν : OrderParameter) (levels : List ℝ)
    (hReg : SpinGlass.BP.GK.GridValueVarianceRegularity V ν levels) :
    ContinuousOn (fun v : SpinGlass.BP.GRID0.Variances V ↦ finiteGridTrial v.1 v.2.1 v.2.2 ν levels)
      {v | v.Feasible} := by
  unfold SpinGlass.BP.GK.GridValueVarianceRegularity at hReg
  obtain ⟨hU, hG⟩ := hReg

  have hEq : ∀ v : SpinGlass.BP.GRID0.Variances V, v.Feasible →
      finiteGridTrial v.1 v.2.1 v.2.2 ν levels =
        (∫ g, finiteGridValue (standardCoeff v g).1 v.2.1 ν levels (standardCoeff v g).2
            ∂standardGaussianVector (Bond V ⊕ V)) / Fintype.card V -
          (v.2.1 / 2) * (∫ q in (0 : ℝ)..1, q * cumulative ν q) := by
    intro v hv
    obtain ⟨hM, hc, hγ⟩ := hv
    have hcont : Continuous (fun ω : Disorder V ↦
        finiteGridValue (fun e ↦ ω (Sum.inl e)) v.2.1 ν levels (fun i ↦ fieldValue ω i)) :=
      (continuous_slice hc hU).comp continuous_disorderCoeff
    unfold finiteGridTrial
    rw [integral_gridDisorderLaw v.1 v.2.2 hM hγ _ hcont]
    rfl
  intro v0 hv0
  obtain ⟨R, hRgt⟩ : ∃ R : ℝ, ‖v0‖ < R := ⟨‖v0‖ + 1, by linarith⟩
  have hR0 : 0 ≤ R := (norm_nonneg v0).trans_lt hRgt |>.le
  obtain ⟨C, hC0, hC⟩ := hG R hR0
  have hnear : ∀ᶠ v in 𝓝[{v : SpinGlass.BP.GRID0.Variances V | v.Feasible}] v0, ‖v‖ < R :=
    eventually_nhdsWithin_of_eventually_nhds
      (Filter.Tendsto.eventually_lt_const hRgt (continuous_norm.tendsto v0))
  have hdom : ContinuousWithinAt
      (fun v : SpinGlass.BP.GRID0.Variances V ↦
        ∫ g, finiteGridValue (standardCoeff v g).1 v.2.1 ν levels (standardCoeff v g).2
          ∂standardGaussianVector (Bond V ⊕ V))
      {v | v.Feasible} v0 := by
    refine continuousWithinAt_of_dominated (bound := fun g ↦ C * (1 + Real.sqrt R * ‖g‖))
      ?_ ?_ ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with v hv
      obtain ⟨-, hc, -⟩ := hv
      exact (((continuous_slice hc hU).comp (continuous_standardCoeff_disorder v))).aestronglyMeasurable
    · filter_upwards [hnear, eventually_mem_nhdsWithin] with v hvR hv
      obtain ⟨-, hc, -⟩ := hv
      refine ae_of_all _ fun g ↦ ?_
      have hc' : v.2.1 ∈ Icc (0 : ℝ) R :=
        ⟨hc, (le_abs_self _).trans ((abs_snd_fst_le_norm v).trans hvR.le)⟩
      have hcurr := hC v.2.1 hc' (standardCoeff v g)
      have hb := norm_standardCoeff_le hvR g
      show ‖finiteGridValue (standardCoeff v g).1 v.2.1 ν levels (standardCoeff v g).2‖ ≤
        C * (1 + Real.sqrt R * ‖g‖)
      rw [Real.norm_eq_abs]
      exact hcurr.trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
    · exact (((integrable_const (1 : ℝ)).add
        ((integrable_norm_standard hMoment (Bond V ⊕ V)).const_mul (Real.sqrt R))).const_mul C)
    · refine ae_of_all _ fun g ↦ ?_
      have hΦ : Continuous (fun v : SpinGlass.BP.GRID0.Variances V ↦
          (v.2.1, standardCoeff v g)) :=
        continuous_snd.fst.prodMk (continuous_standardCoeff_variances g)
      have hmaps : MapsTo (fun v : SpinGlass.BP.GRID0.Variances V ↦ (v.2.1, standardCoeff v g))
          {v | v.Feasible} (Ici 0 ×ˢ univ) := fun v hv ↦ by
        obtain ⟨-, h2, -⟩ := hv
        exact ⟨h2, mem_univ _⟩
      have hpt : ContinuousWithinAt
          (fun z : ℝ × ((Bond V → ℝ) × (V → ℝ)) ↦ finiteGridValue z.2.1 z.1 ν levels z.2.2)
          (Ici 0 ×ˢ univ) (v0.2.1, standardCoeff v0 g) := by
        obtain ⟨-, h2, -⟩ := hv0
        exact hU _ ⟨h2, mem_univ _⟩
      exact ContinuousWithinAt.comp (f := fun v : SpinGlass.BP.GRID0.Variances V ↦
        (v.2.1, standardCoeff v g)) hpt hΦ.continuousWithinAt hmaps
  have hsec : Continuous (fun v : SpinGlass.BP.GRID0.Variances V ↦
      v.2.1 / 2 * (∫ q in (0 : ℝ)..1, q * cumulative ν q)) := by
    fun_prop
  have hfin := (hdom.div_const (Fintype.card V : ℝ)).sub hsec.continuousWithinAt
  exact hfin.congr (fun v hv ↦ hEq v hv) (hEq v0 hv0)

end EnergyContinuity

section Integrability

variable {V : Type} [Fintype V]

theorem integrable_potential (hMoment : SpinGlass.BP.GK.GaussianExponentialMoment)
    (p : SpinGlass.BP.GRID0.Trial V) (hp : p.Valid)
    (hReg : ∀ levels, SpinGlass.BP.GK.GridValueVarianceRegularity V p.law levels) (q : ℝ) :
    Integrable (fun disorder : Disorder V ↦
        p.potential (fun e ↦ disorder (Sum.inl e)) q (fieldValue disorder))
      (gridDisorderLaw p.variances.1 p.variances.2.2) := by
  obtain ⟨hU, hG⟩ := hReg (q :: p.tailAt q)
  obtain ⟨hM, hc, hγ⟩ := hp.2.1
  obtain ⟨C, hC0, hC⟩ := hG p.variances.2.1 hc
  have hcont := continuous_slice (levels := q :: p.tailAt q) hc hU
  have hmeas : Continuous (fun ω : Disorder V ↦
      p.potential (fun e ↦ ω (Sum.inl e)) q (fieldValue ω)) :=
    hcont.comp continuous_disorderCoeff
  refine Integrable.mono'
    (((integrable_const (1 : ℝ)).add
      (integrable_norm_gridDisorderLaw hMoment p.variances.1 p.variances.2.2 hM hγ)).const_mul C)
    hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  show ‖p.potential (fun e ↦ ω (Sum.inl e)) q (fieldValue ω)‖ ≤ C * (1 + ‖ω‖)
  have h1 := hC p.variances.2.1 ⟨hc, le_rfl⟩ ((fun e : Bond V ↦ ω (Sum.inl e)), fieldValue ω)
  refine (Real.norm_eq_abs _).le.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hC0))
  linarith [norm_disorderCoeff_le ω]

end Integrability

theorem main : SpinGlass.BP.GK.EnergyAndIntegrability := by
  unfold SpinGlass.BP.GK.EnergyAndIntegrability
  intro hMoment V _ p hp hReg
  refine ⟨fun q _ ↦ integrable_potential hMoment p hp hReg q, ?_⟩
  exact continuousOn_finiteGridTrial hMoment p.law p.levels (hReg p.levels)

end

end SpinGlass.W.GK047
