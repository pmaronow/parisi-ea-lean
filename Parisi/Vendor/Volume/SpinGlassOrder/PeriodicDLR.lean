-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffLimit
public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffTail
public import Parisi.Vendor.Volume.SpinGlassOrder.Metastate
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.MeasureTheory.Constructions.Cylinders

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped Classical ENNReal ProbabilityTheory Topology

noncomputable section

private theorem ofReal_integral_cutoffResidual_periodic_le {d : ℕ}
    {K : Lattice d → ℝ} {t γ : ℝ} (ht : 0 ≤ t) {L : JointLaw d}
    {Ks : ∀ n, Torus d n → ℝ} (hKs : IsAdmissible K Ks) {j : ℕ → ℕ}
    (hL : TorusSubsequenceConverges Ks t γ j L) (Λ W : Finset (Lattice d)) (R : ℕ)
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    ENNReal.ofReal (∫ p, cutoffResidual Λ R f p ∂(L : Measure (DisorderState d))) ≤
      cutoffTailFactor Λ.card t C * limsup (fun n => torusSqrtTail (Ks n) R) atTop := by
  let a := cutoffTailFactor Λ.card t C
  let tail (n : ℕ) := torusSqrtTail (Ks n) R
  let error (m : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (∫ p, cutoffResidual Λ R f p ∂torusJointLaw (Ks (j m)) t γ)
  have hConv : Tendsto error atTop
      (𝓝 (ENNReal.ofReal (∫ p, cutoffResidual Λ R f p ∂(L : Measure (DisorderState d))))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.2 (cutoffResidualTest Λ W R f hf hC))
  have hBound : ∀ᶠ m in atTop, error m ≤ a * tail (j m) := by
    filter_upwards [hL.1.tendsto_atTop.eventually hKs.1,
      hL.1.tendsto_atTop.eventually (eventually_latticeCutoffSites_embed Λ W R)] with m hKm hGeom
    exact ofReal_integral_cutoffResidual_torus_le Λ W hGeom.1 hGeom.2 hKm ht γ f hf hC
  have hTail :
      limsup (fun m => tail (j m)) atTop ≤ limsup tail atTop :=
    hL.1.tendsto_atTop.limsup_comp_le_limsup (u := tail)
  rw [← hConv.limsup_eq]
  calc
    _ ≤ limsup (fun m => a * tail (j m)) atTop := limsup_le_limsup hBound
    _ = a * limsup (fun m => tail (j m)) atTop :=
      ENNReal.limsup_const_mul_of_ne_top (cutoffTailFactor_ne_top Λ.card t C)
    _ ≤ _ := mul_le_mul' le_rfl hTail

private theorem ae_rows_of_periodic {d : ℕ} {K : Lattice d → ℝ} (hK : IsKernel K)
    (hS : Summable (fun z => Real.sqrt (K z))) {t γ : ℝ} (ht : 0 ≤ t) {L : JointLaw d}
    (hL : IsPeriodicLimit K t γ L) :
    ∀ᵐ p ∂(L : Measure (DisorderState d)), HasSummableRows p.1 := by
  have hRows : ∀ᵐ ω ∂(L : Measure (DisorderState d)).map Prod.fst, HasSummableRows ω := by
    rw [periodicLimit_disorder_marginal hL]
    exact ae_hasSummableRows hK hS ht γ
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_hasSummableRows d)).mp hRows

theorem ae_fullResidual_eq_zero_periodic {d : ℕ} {K : Lattice d → ℝ} (hK : IsKernel K)
    (hS : Summable (fun z => Real.sqrt (K z))) {t γ : ℝ} (ht : 0 ≤ t) {L : JointLaw d}
    (hL : IsPeriodicLimit K t γ L) (Λ W : Finset (Lattice d))
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    ∀ᵐ p ∂(L : Measure (DisorderState d)), fullResidual Λ f p = 0 := by
  let μ : Measure (DisorderState d) := L
  have hRows := ae_rows_of_periodic hK hS ht hL
  obtain ⟨Ks, hKs, j, hj, hWeak⟩ := hL
  let a := cutoffTailFactor Λ.card t C
  have hUpper :
      Tendsto (fun R => a * limsup (fun n => torusSqrtTail (Ks n) R) atTop) atTop (𝓝 0) := by
    simpa only [a, Function.comp_def, mul_zero] using
      (ENNReal.continuous_const_mul (cutoffTailFactor_ne_top Λ.card t C)).continuousAt.tendsto.comp hKs.2.2
  have hTruncated :
      Tendsto (fun R => ENNReal.ofReal (∫ p, cutoffResidual Λ R f p ∂μ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le)
      (fun R => ofReal_integral_cutoffResidual_periodic_le ht hKs ⟨hj, hWeak⟩ Λ W R f hf hC)
  have hFull := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_integral_cutoffResidual Λ W f hf hC L hRows)
  have hE : (∫ p, fullResidual Λ f p ∂μ) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (tendsto_nhds_unique hFull hTruncated))
      (integral_nonneg (fun _ => abs_nonneg _))
  have hPoint : ∀ᵐ p ∂μ, Tendsto (fun R => cutoffResidual Λ R f p) atTop (𝓝 (fullResidual Λ f p)) :=
    hRows.mono fun p hp => tendsto_cutoffResidual Λ W f hf hC p hp
  have hMeas : AEStronglyMeasurable (fullResidual Λ f) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun R => (continuous_cutoffResidual Λ W R f hf).measurable.aestronglyMeasurable) hPoint
  have hBound : ∀ᵐ p ∂μ, ‖fullResidual Λ f p‖ ≤ 2 * C := by
    filter_upwards [hPoint] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ fullResidual Λ f p from abs_nonneg _)]
    exact le_of_tendsto hp (Eventually.of_forall fun R => cutoffResidual_le Λ R f hC p)
  have hi : Integrable (fullResidual Λ f) μ :=
    (integrable_const (2 * C)).mono' hMeas hBound
  exact (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hE

private theorem probability_eq_of_cylinder_atoms {d : ℕ} (μ ν : State (Lattice d))
    (h : ∀ (W : Finset (Lattice d)) (s : Config W),
      (μ : Measure (Config (Lattice d))) (W.restrict ⁻¹' {s}) =
        (ν : Measure (Config (Lattice d))) (W.restrict ⁻¹' {s})) :
    μ = ν := by
  apply Subtype.ext
  change (μ : Measure (Config (Lattice d))) = (ν : Measure (Config (Lattice d)))
  have : IsFiniteMeasure (μ : Measure (Config (Lattice d))) := inferInstance
  refine ext_of_generate_finite (measurableCylinders (fun _ : Lattice d => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro A hA
  obtain ⟨W, B, hB, rfl⟩ := (mem_measurableCylinders A).mp hA
  let restrict : Config (Lattice d) → Config W := W.restrict
  have hr : Measurable restrict := W.measurable_restrict
  have hMap : (μ : Measure (Config (Lattice d))).map restrict =
      (ν : Measure (Config (Lattice d))).map restrict := by
    apply Measure.ext_of_singleton
    intro s
    have hs : MeasurableSet ({s} : Set (Config W)) := measurableSet_singleton s
    rw [Measure.map_apply hr hs, Measure.map_apply hr hs]
    exact h W s
  change (μ : Measure (Config (Lattice d))) (restrict ⁻¹' B) =
    (ν : Measure (Config (Lattice d))) (restrict ⁻¹' B)
  rw [← Measure.map_apply hr hB, hMap, Measure.map_apply hr hB]

private theorem event_eq_of_probability_update_zero {X : Type*} [MeasurableSpace X]
    (μ ν : ProbabilityMeasure X) (update : X → ProbabilityMeasure X)
    (hm : Measurable (fun ζ => (update ζ : Measure X)))
    (hb : (ν : Measure X) = (μ : Measure X).bind (fun ζ => (update ζ : Measure X)))
    (A : Set X) (hA : MeasurableSet A)
    (h : |(∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂(μ : Measure X)) -
      ∫ ζ, (∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂(update ζ : Measure X))
        ∂(μ : Measure X)| = 0) :
    (ν : Measure X) A = (μ : Measure X) A := by
  let f := A.indicator (fun _ => (1 : ℝ))
  have hEvent : Measurable (fun ζ => (update ζ : Measure X) A) :=
    (Measure.measurable_coe hA).comp hm
  have hFin : ∀ᵐ ζ ∂(μ : Measure X), (update ζ : Measure X) A < ∞ :=
    Eventually.of_forall fun ζ => measure_lt_top (update ζ : Measure X) A
  have hBind : ((ν : Measure X) A).toReal =
      ∫ ζ, ((update ζ : Measure X) A).toReal ∂(μ : Measure X) := by
    rw [hb, Measure.bind_apply hA hm.aemeasurable]
    exact (integral_toReal hEvent.aemeasurable hFin).symm
  have hInd (m : Measure X) : (∫ σ, f σ ∂m) = (m A).toReal :=
    integral_indicator_one hA
  have hEq := sub_eq_zero.mp (abs_eq_zero.mp h)
  have hInner : (∫ ζ, (∫ σ, f σ ∂(update ζ : Measure X)) ∂(μ : Measure X)) =
      ∫ ζ, ((update ζ : Measure X) A).toReal ∂(μ : Measure X) :=
    integral_congr_ae (Eventually.of_forall fun ζ => hInd (update ζ))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (ν : Measure X) A)
    (measure_ne_top (μ : Measure X) A)).mp
      (hBind.trans (hInner.symm.trans (hEq.symm.trans (hInd μ))))

private theorem event_eq_of_fullResidual_zero {d : ℕ} (Λ : Finset (Lattice d))
    (p : DisorderState d) (A : Set (Config (Lattice d))) (hA : MeasurableSet A)
    (h : fullResidual Λ (A.indicator (fun _ => (1 : ℝ))) p = 0) :
    (averagedGibbsUpdate Λ p.1 p.2 : Measure (Config (Lattice d))) A =
      (p.2 : Measure (Config (Lattice d))) A :=
  event_eq_of_probability_update_zero p.2 (averagedGibbsUpdate Λ p.1 p.2) (gibbsUpdate Λ p.1)
    (fixedUpdateKernel _ (gibbsUpdate_toMeasure_measurable Λ) p.1).measurable rfl A hA h

theorem periodicLimit_gibbs_support {d : ℕ} {K : Lattice d → ℝ} (hK : IsKernel K)
    (hS : Summable (fun z => Real.sqrt (K z))) {t γ : ℝ} (ht : 0 ≤ t) {L : JointLaw d}
    (hL : IsPeriodicLimit K t γ L) :
    ∀ᵐ p ∂(L : Measure (DisorderState d)), IsGibbs p.1 p.2 := by
  let atom (W : Finset (Lattice d)) (s : Config W) : Set (Config (Lattice d)) :=
    W.restrict ⁻¹' {s}
  let test (W : Finset (Lattice d)) (s : Config W) :=
    (atom W s).indicator (fun _ => (1 : ℝ))
  have hAll : ∀ᵐ p ∂(L : Measure (DisorderState d)),
      ∀ (Λ W : Finset (Lattice d)) (s : Config W), fullResidual Λ (test W s) p = 0 := by
    rw [ae_all_iff]
    intro Λ
    rw [ae_all_iff]
    intro W
    rw [ae_all_iff]
    intro s
    apply ae_fullResidual_eq_zero_periodic hK hS ht hL Λ W (test W s) (C := 1)
    · intro σ τ hEq
      have hR : W.restrict σ = W.restrict τ := funext fun x => hEq x x.2
      by_cases h : W.restrict σ = s
      · have h' := hR.symm.trans h
        simp [test, atom, h, h']
      · have h' : W.restrict τ ≠ s := fun he => h (hR.trans he)
        simp [test, atom, h, h']
    · intro σ
      by_cases h : σ ∈ atom W s <;> simp [test, h]
  filter_upwards [ae_rows_of_periodic hK hS ht hL, hAll] with p hp h
  refine (isGibbs_iff_averagedUpdate_eq p.1 p.2).mpr ⟨hp, fun Λ => ?_⟩
  apply probability_eq_of_cylinder_atoms
  intro W s
  exact event_eq_of_fullResidual_zero Λ p (atom W s)
    (W.measurable_restrict (measurableSet_singleton s)) (h Λ W s)

theorem periodicLimit_gibbs_disintegration {d : ℕ} {K : Lattice d → ℝ} (hK : IsKernel K)
    (hS : Summable (fun z => Real.sqrt (K z))) {t γ : ℝ} (ht : 0 ≤ t) {L : JointLaw d}
    (hL : IsPeriodicLimit K t γ L) :
    ∃ κ : ProbabilityTheory.Kernel (Disorder (Lattice d)) (State (Lattice d)),
      ∃ _ : ProbabilityTheory.IsMarkovKernel κ,
        (disorderLaw K t γ) ⊗ₘ κ = (L : Measure (DisorderState d)) ∧
        ∀ᵐ ω ∂disorderLaw K t γ, ∀ᵐ Γ ∂κ ω, IsGibbs ω Γ :=
  conditionalGibbsSupport (measurableSet_isGibbs d) (periodicLimit_disorder_marginal hL)
    (periodicLimit_gibbs_support hK hS ht hL)

theorem periodicMetastate {d : ℕ} {K : Lattice d → ℝ} (hK : IsKernel K)
    (hS : Summable (fun z => Real.sqrt (K z))) {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) :
    MetastateClaim K t γ where
  tight := fun _ hKs => torusJointLaw_tight ht hKs
  limitExists := fun _ hKs => periodicSubsequenceOfTightness (torusJointLaw_tight ht hKs)
  stationary := fun _ hL => periodicLimit_stationary hL
  marginal := fun _ hL => periodicLimit_disorder_marginal hL
  support := fun _ hL => periodicLimit_gibbs_support hK hS ht hL
  disintegration := fun _ hL => periodicLimit_gibbs_disintegration hK hS ht hL
  replicaConverges := fun _ _ _ _ h _ _ hf => replicaCylinderConverges h hf

end

end SpinGlass
