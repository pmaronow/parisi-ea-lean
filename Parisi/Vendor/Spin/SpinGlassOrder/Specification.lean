-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Parisi.Vendor.Spin.SpinGlassOrder.AbsoluteRows
public import Parisi.Vendor.Spin.SpinGlassOrder.AtomicNormalization
public import Parisi.Vendor.Spin.SpinGlassOrder.PeriodicLimits
public import Parisi.Vendor.Spin.SpinGlassOrder.StateSampling

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal ProbabilityTheory Topology

noncomputable section

@[fun_prop] theorem resample_measurable {d : ℕ} (Λ : Finset (Lattice d)) (s : Config Λ) :
    Measurable (resample Λ s) := by
  apply measurable_pi_iff.mpr
  intro x
  by_cases hx : x ∈ Λ
  · simpa only [resample, dite_eq_left hx] using
      (measurable_const : Measurable (fun _ : Config (Lattice d) => s ⟨x, hx⟩))
  · simpa only [resample, dite_eq_right hx] using
      (measurable_pi_apply x : Measurable (fun ζ : Config (Lattice d) => ζ x))

@[fun_prop] theorem localExponent_measurable {d : ℕ} (Λ : Finset (Lattice d)) :
    Measurable (fun p : Disorder (Lattice d) × Config (Lattice d) =>
      localExponent Λ p.1 p.2) := by
  simp only [localExponent, fieldValue]
  apply Measurable.add
  · apply Measurable.tsum
    intro e
    by_cases h : ∃ x ∈ Λ, x ∈ e.val
    · simp only [ite_eq_left h]
      fun_prop
    · simp only [ite_eq_right h]
      exact measurable_const
  · fun_prop

private theorem continuous_spin_site {α : Type} (x : α) :
    Continuous (fun σ : Config α => spin σ x) :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply x)

theorem localExponent_continuous {d : ℕ} (Λ : Finset (Lattice d))
    {ω : Disorder (Lattice d)} (hω : HasSummableRows ω) :
    Continuous (localExponent Λ ω) := by
  let term (σ : Config (Lattice d)) (e : Bond (Lattice d)) :=
    if ∃ x ∈ Λ, x ∈ e.val then ω (Sum.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2 else 0
  let bound (e : Bond (Lattice d)) :=
    if ∃ x ∈ Λ, x ∈ e.val then |ω (Sum.inl e)| else 0
  have hNorm (σ : Config (Lattice d)) (e : Bond (Lattice d)) : ‖term σ e‖ = bound e := by
    by_cases he : ∃ x ∈ Λ, x ∈ e.val
    · simp only [term, bound, he, ite_true, Real.norm_eq_abs, abs_mul, abs_spin, mul_one]
    · simp only [term, bound, he, ite_false, norm_zero]
  have hSum : Summable bound := by
    refine (localBondExponent_abs_summable Λ ω hω (fun _ => true)).congr fun e => ?_
    by_cases he : ∃ x ∈ Λ, x ∈ e.val
    · simp [bound, he, abs_mul, abs_spin]
    · simp [bound, he]
  have hTerm (e : Bond (Lattice d)) : Continuous (fun σ => term σ e) := by
    by_cases he : ∃ x ∈ Λ, x ∈ e.val
    · simp only [term, he, ite_true]
      exact (continuous_const.mul (continuous_spin_site e.val.out.1)).mul
        (continuous_spin_site e.val.out.2)
    · simp only [term, he, ite_false]
      exact continuous_const
  have hBonds : Continuous (fun σ => ∑' e, term σ e) := by
    rw [continuous_iff_continuousAt]
    intro ζ
    exact tendsto_tsum_of_dominated_convergence hSum
      (fun e => (hTerm e).tendsto ζ) (Eventually.of_forall fun σ e => (hNorm σ e).le)
  have hFields : Continuous (fun σ : Config (Lattice d) =>
      ∑ x ∈ Λ, fieldValue ω x * spin σ x) :=
    continuous_finsetSum Λ fun x _ => continuous_const.mul (continuous_spin_site x)
  have hEq : localExponent Λ ω = ((fun σ => ∑' e, term σ e) +
      fun σ => ∑ x ∈ Λ, fieldValue ω x * spin σ x) := by
    funext σ
    simp only [localExponent, Pi.add_apply]
    congr 1
    apply tsum_congr
    intro e
    by_cases he : ∃ x ∈ Λ, x ∈ e.val <;> simp [term, he]
  rw [hEq]
  exact hBonds.add hFields

def gibbsWeights {α : Type} (Λ : Finset α) (ω : Disorder α) (ζ : Config α)
    (s : Config Λ) : ℝ≥0 :=
  (Real.exp (localExponent Λ ω (resample Λ s ζ))).toNNReal

theorem gibbsUpdate_eq_normalize_atoms {α : Type} (Λ : Finset α)
    (ω : Disorder α) (ζ : Config α) :
    gibbsUpdate Λ ω ζ =
      (atomicMeasure (gibbsWeights Λ ω ζ) (fun s => resample Λ s ζ)).normalize := rfl

theorem gibbsWeights_total_ne_zero {α : Type} (Λ : Finset α)
    (ω : Disorder α) (ζ : Config α) :
    (∑ s : Config Λ, gibbsWeights Λ ω ζ s) ≠ 0 :=
  (Finset.sum_pos (fun _ _ => Real.toNNReal_pos.mpr (Real.exp_pos _))
    Finset.univ_nonempty).ne'

theorem gibbsUpdate_apply_weights {α : Type} (Λ : Finset α) (ω : Disorder α)
    (ζ : Config α) (A : Set (Config α)) (hA : MeasurableSet A) :
    (gibbsUpdate Λ ω ζ : Measure (Config α)) A =
      (∑ s : Config Λ, (gibbsWeights Λ ω ζ s : ℝ≥0∞))⁻¹ *
      ∑ s : Config Λ, (gibbsWeights Λ ω ζ s : ℝ≥0∞) *
        A.indicator (fun _ => (1 : ℝ≥0∞)) (resample Λ s ζ) := by
  rw [gibbsUpdate_eq_normalize_atoms]
  exact normalize_atomicMeasure_apply _ _ (gibbsWeights_total_ne_zero Λ ω ζ) A hA

theorem gibbsUpdate_apply_weights_real {α : Type} (Λ : Finset α) (ω : Disorder α)
    (ζ : Config α) (A : Set (Config α)) (hA : MeasurableSet A) :
    ((gibbsUpdate Λ ω ζ : Measure (Config α)) A).toReal =
      (∑ s : Config Λ, A.indicator (fun _ => (1 : ℝ)) (resample Λ s ζ) *
        (gibbsWeights Λ ω ζ s : ℝ)) / (∑ s : Config Λ, (gibbsWeights Λ ω ζ s : ℝ)) := by
  rw [gibbsUpdate_eq_normalize_atoms]
  exact normalize_atomicMeasure_apply_real _ _ (gibbsWeights_total_ne_zero Λ ω ζ) A hA

theorem gibbsWeights_measurable {d : ℕ} (Λ : Finset (Lattice d)) (s : Config Λ) :
    Measurable (fun p : Disorder (Lattice d) × Config (Lattice d) => gibbsWeights Λ p.1 p.2 s) := by
  have hExponent : Measurable (fun p : Disorder (Lattice d) × Config (Lattice d) =>
      localExponent Λ p.1 (resample Λ s p.2)) :=
    (localExponent_measurable Λ).comp
      (measurable_fst.prodMk ((resample_measurable Λ s).comp measurable_snd))
  exact measurable_real_toNNReal.comp (Real.continuous_exp.measurable.comp hExponent)

private theorem measurable_normalize_atoms_apply {I Ω P : Type*} [Fintype I]
    [MeasurableSpace Ω] [Nonempty Ω] [MeasurableSpace P]
    (w : P → I → ℝ≥0) (loc : P → I → Ω) (hw : ∀ i, Measurable (fun p => w p i))
    (hl : ∀ i, Measurable (fun p => loc p i)) (hn : ∀ p, ∑ i, w p i ≠ 0)
    (A : Set Ω) (hA : MeasurableSet A) :
    Measurable (fun p => (((atomicMeasure (w p) (loc p)).normalize : Measure Ω) A)) := by
  let weights (i : I) (p : P) : ℝ≥0∞ := w p i
  let event (i : I) (p : P) : ℝ≥0∞ := A.indicator (fun _ => 1) (loc p i)
  have hWeights (i : I) : Measurable (weights i) := (hw i).coe_nnreal_ennreal
  have hEvent (i : I) : Measurable (event i) :=
    (measurable_const.indicator hA).comp (hl i)
  have hDenom : Measurable (fun p => ∑ i, weights i p) :=
    Finset.measurable_fun_sum _ (fun i _ => hWeights i)
  have hNumer : Measurable (fun p => ∑ i, weights i p * event i p) :=
    Finset.measurable_fun_sum _ (fun i _ => (hWeights i).mul (hEvent i))
  have hFormula (p : P) :
      ((atomicMeasure (w p) (loc p)).normalize : Measure Ω) A =
        (∑ i, weights i p)⁻¹ * ∑ i, weights i p * event i p :=
    normalize_atomicMeasure_apply (w p) (loc p) (hn p) A hA
  simp_rw [hFormula]
  exact hDenom.inv.mul hNumer

private theorem gibbsUpdate_event_measurable_of_parts {α : Type} (Λ : Finset α)
    (hw : ∀ s, Measurable (fun p : Disorder α × Config α => gibbsWeights Λ p.1 p.2 s))
    (hl : ∀ s, Measurable (fun p : Disorder α × Config α => resample Λ s p.2))
    (A : Set (Config α)) (hA : MeasurableSet A) :
    Measurable (fun p : Disorder α × Config α => (gibbsUpdate Λ p.1 p.2 : Measure _) A) := by
  have hFormula (p : Disorder α × Config α) :
      gibbsUpdate Λ p.1 p.2 =
        (atomicMeasure (gibbsWeights Λ p.1 p.2) (fun s => resample Λ s p.2)).normalize :=
    gibbsUpdate_eq_normalize_atoms Λ p.1 p.2
  simp_rw [hFormula]
  exact measurable_normalize_atoms_apply _ _ hw hl
    (fun p => gibbsWeights_total_ne_zero Λ p.1 p.2) A hA

theorem gibbsUpdate_event_measurable {d : ℕ} (Λ : Finset (Lattice d))
    (A : Set (Config (Lattice d))) (hA : MeasurableSet A) :
    Measurable (fun p : Disorder (Lattice d) × Config (Lattice d) =>
      (gibbsUpdate Λ p.1 p.2 : Measure (Config (Lattice d))) A) :=
  gibbsUpdate_event_measurable_of_parts Λ (gibbsWeights_measurable Λ)
    (fun s => (resample_measurable Λ s).comp measurable_snd) A hA

theorem gibbsUpdate_toMeasure_measurable {d : ℕ} (Λ : Finset (Lattice d)) :
    Measurable (fun p : Disorder (Lattice d) × Config (Lattice d) =>
      (gibbsUpdate Λ p.1 p.2 : Measure (Config (Lattice d)))) :=
  Measure.measurable_of_measurable_coe _ (gibbsUpdate_event_measurable Λ)

theorem gibbsUpdate_measurable {d : ℕ} (Λ : Finset (Lattice d)) :
    Measurable (fun p : Disorder (Lattice d) × Config (Lattice d) => gibbsUpdate Λ p.1 p.2) :=
  (gibbsUpdate_toMeasure_measurable Λ).subtype_mk

private theorem resample_continuous {d : ℕ} (Λ : Finset (Lattice d)) (s : Config Λ) :
    Continuous (resample Λ s) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ Λ
  · simpa only [resample, dite_eq_left hx] using
      (continuous_const : Continuous (fun _ : Config (Lattice d) => s ⟨x, hx⟩))
  · simpa only [resample, dite_eq_right hx] using
      (continuous_apply x : Continuous (fun ζ : Config (Lattice d) => ζ x))

private theorem continuous_normalize_atoms {I Ω P : Type*} [Fintype I]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Nonempty Ω]
    [TopologicalSpace P]
    (w : P → I → ℝ≥0) (loc : P → I → Ω) (hw : ∀ i, Continuous (fun p => w p i))
    (hl : ∀ i, Continuous (fun p => loc p i)) (hn : ∀ p, ∑ i, w p i ≠ 0) :
    Continuous (fun p => (atomicMeasure (w p) (loc p)).normalize) := by
  let μ (p : P) : FiniteMeasure Ω := atomicMeasure (w p) (loc p)
  have hAtom (i : I) : Continuous (fun p => finiteDiracAtom (loc p i)) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.comp (continuous_diracProba.comp (hl i))
  have hμ : Continuous μ := by
    change Continuous (fun p : P => ∑ i, w p i • finiteDiracAtom (loc p i))
    exact continuous_finsetSum _ fun i _ => (hw i).smul (hAtom i)
  have hNonzero (p : P) : μ p ≠ 0 := by
    apply (μ p).mass_nonzero_iff.mp
    exact (atomicMeasure_mass (w p) (loc p)).symm ▸ hn p
  exact continuous_iff_continuousAt.mpr fun p =>
    FiniteMeasure.tendsto_normalize_of_tendsto (hμ.tendsto p) (hNonzero p)

private theorem gibbsUpdate_continuous_of_parts {α : Type} [OpensMeasurableSpace (Config α)]
    (Λ : Finset α) (ω : Disorder α)
    (hw : ∀ s, Continuous (fun ζ => gibbsWeights Λ ω ζ s))
    (hl : ∀ s, Continuous (resample Λ s)) :
    Continuous (gibbsUpdate Λ ω) := by
  have hUpdate : gibbsUpdate Λ ω = fun ζ =>
      (atomicMeasure (gibbsWeights Λ ω ζ) (fun s => resample Λ s ζ)).normalize :=
    funext (gibbsUpdate_eq_normalize_atoms Λ ω)
  rw [hUpdate]
  exact continuous_normalize_atoms _ _ hw hl (gibbsWeights_total_ne_zero Λ ω)

theorem gibbsUpdate_continuous {d : ℕ} (Λ : Finset (Lattice d))
    {ω : Disorder (Lattice d)} (hω : HasSummableRows ω) :
    Continuous (gibbsUpdate Λ ω) :=
  gibbsUpdate_continuous_of_parts Λ ω (fun s =>
    continuous_real_toNNReal.comp (Real.continuous_exp.comp
      ((localExponent_continuous Λ hω).comp (resample_continuous Λ s)))) (resample_continuous Λ)

def fixedUpdateKernel {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) (d : D) : Kernel X X :=
  ⟨fun x => (update (d, x) : Measure X), hm.comp (measurable_const.prodMk measurable_id)⟩

instance fixedUpdateKernel_isMarkov {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) (d : D) :
    IsMarkovKernel (fixedUpdateKernel update hm d) := by
  constructor
  intro x
  change IsProbabilityMeasure (update (d, x) : Measure X)
  infer_instance

def averagedUpdate {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) (d : D)
    (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨fixedUpdateKernel update hm d ∘ₘ (ν : Measure X), inferInstance⟩

private theorem averagedUpdate_apply {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) (d : D)
    (ν : ProbabilityMeasure X) (A : Set X) (hA : MeasurableSet A) :
    (averagedUpdate update hm d ν : Measure X) A =
      ∫⁻ x, (update (d, x) : Measure X) A ∂(ν : Measure X) :=
  Measure.bind_apply hA (fixedUpdateKernel update hm d).aemeasurable

private theorem averagedUpdate_measurable {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) :
    Measurable (fun p : D × ProbabilityMeasure X => averagedUpdate update hm p.1 p.2) := by
  let κ : Kernel (D × ProbabilityMeasure X) X :=
    ⟨fun p => (p.2 : Measure X), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel κ := by
    constructor
    intro p
    change IsProbabilityMeasure (p.2 : Measure X)
    infer_instance
  have h : Measurable (fun p : D × ProbabilityMeasure X =>
      (averagedUpdate update hm p.1 p.2 : Measure X)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hEval : Measurable (fun p : (D × ProbabilityMeasure X) × X =>
        (update (p.1.1, p.2) : Measure X) A) :=
      (Measure.measurable_coe hA).comp
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    simp_rw [averagedUpdate_apply update hm _ _ A hA]
    exact hEval.lintegral_kernel_prod_right' (κ := κ)
  exact h.subtype_mk

private theorem averagedUpdate_apply_real {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) (d : D)
    (ν : ProbabilityMeasure X) (A : Set X) (hA : MeasurableSet A) :
    ((averagedUpdate update hm d ν : Measure X) A).toReal =
      ∫ x, ((update (d, x) : Measure X) A).toReal ∂(ν : Measure X) := by
  have hEval : Measurable (fun x => (update (d, x) : Measure X) A) :=
    (fixedUpdateKernel update hm d).measurable_coe hA
  rw [averagedUpdate_apply update hm d ν A hA, ← integral_toReal hEval.aemeasurable]
  exact Eventually.of_forall fun _ => measure_lt_top _ _

private theorem averagedUpdate_integral {D X : Type*} [MeasurableSpace D]
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) (d : D)
    (ν : ProbabilityMeasure X) (f : BoundedContinuousFunction X ℝ) :
    (∫ x, f x ∂(averagedUpdate update hm d ν : Measure X)) =
      ∫ x, (∫ y, f y ∂(update (d, x) : Measure X)) ∂(ν : Measure X) := by
  change (∫ x, f x ∂(fixedUpdateKernel update hm d ∘ₘ (ν : Measure X))) = _
  rw [Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp (f.integrable _)

private theorem averagedUpdate_continuous {D X : Type*} [MeasurableSpace D]
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (update : D × X → ProbabilityMeasure X)
    (hm : Measurable (fun p => (update p : Measure X))) (d : D)
    (hc : Continuous (fun x => update (d, x))) :
    Continuous (averagedUpdate update hm d) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let test : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨(fun x => ∫ y, f y ∂(update (d, x) : Measure X)),
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hc⟩
  simp_rw [averagedUpdate_integral update hm d]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction test

def averagedGibbsUpdate {d : ℕ} (Λ : Finset (Lattice d)) (ω : Disorder (Lattice d))
    (Γ : State (Lattice d)) : State (Lattice d) :=
  averagedUpdate (fun p : Disorder (Lattice d) × Config (Lattice d) => gibbsUpdate Λ p.1 p.2)
    (gibbsUpdate_toMeasure_measurable Λ) ω Γ

theorem averagedGibbsUpdate_measurable {d : ℕ} (Λ : Finset (Lattice d)) :
    Measurable (fun p : DisorderState d => averagedGibbsUpdate Λ p.1 p.2) :=
  averagedUpdate_measurable _ (gibbsUpdate_toMeasure_measurable Λ)

theorem averagedGibbsUpdate_continuous {d : ℕ} (Λ : Finset (Lattice d))
    {ω : Disorder (Lattice d)} (hω : HasSummableRows ω) :
    Continuous (averagedGibbsUpdate Λ ω) :=
  averagedUpdate_continuous _ (gibbsUpdate_toMeasure_measurable Λ) ω
    (gibbsUpdate_continuous Λ hω)

private theorem gibbsWeights_coe_real {α : Type} (Λ : Finset α) (ω : Disorder α) (ζ : Config α)
    (s : Config Λ) :
    (gibbsWeights Λ ω ζ s : ℝ) = Real.exp (localExponent Λ ω (resample Λ s ζ)) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

private theorem averagedUpdate_gibbs_apply_real {α : Type} (Λ : Finset α)
    (hm : Measurable (fun p : Disorder α × Config α => (gibbsUpdate Λ p.1 p.2 : Measure (Config α))))
    (ω : Disorder α) (Γ : State α) (A : Set (Config α)) (hA : MeasurableSet A) :
    ((averagedUpdate (fun p => gibbsUpdate Λ p.1 p.2) hm ω Γ : Measure (Config α)) A).toReal =
      ∫ ζ, (∑ s : Config Λ,
          A.indicator (fun _ => (1 : ℝ)) (resample Λ s ζ) *
            Real.exp (localExponent Λ ω (resample Λ s ζ))) /
        (∑ s : Config Λ, Real.exp (localExponent Λ ω (resample Λ s ζ)))
        ∂(Γ : Measure (Config α)) := by
  rw [averagedUpdate_apply_real _ hm ω Γ A hA]
  simp_rw [gibbsUpdate_apply_weights_real Λ ω _ A hA, gibbsWeights_coe_real]

private theorem isGibbs_iff_average_fixed {α : Type}
    (hm : ∀ Λ : Finset α, Measurable (fun p : Disorder α × Config α =>
      (gibbsUpdate Λ p.1 p.2 : Measure (Config α))))
    (ω : Disorder α) (Γ : State α) :
    IsGibbs ω Γ ↔ HasSummableRows ω ∧
      ∀ Λ : Finset α, averagedUpdate (fun p => gibbsUpdate Λ p.1 p.2) (hm Λ) ω Γ = Γ := by
  constructor
  · rintro ⟨hRows, hDLR⟩
    refine ⟨hRows, fun Λ => ?_⟩
    apply Subtype.ext
    ext A hA
    have hEval := (averagedUpdate_gibbs_apply_real Λ (hm Λ) ω Γ A hA).trans (hDLR Λ A hA).symm
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top (averagedUpdate (fun p => gibbsUpdate Λ p.1 p.2) (hm Λ) ω Γ :
        Measure (Config α)) A)
      (measure_ne_top (Γ : Measure (Config α)) A)).mp hEval
  · rintro ⟨hRows, hFixed⟩
    refine ⟨hRows, fun Λ A hA => ?_⟩
    have hEval := averagedUpdate_gibbs_apply_real Λ (hm Λ) ω Γ A hA
    rw [hFixed Λ] at hEval
    exact hEval

theorem isGibbs_iff_averagedUpdate_eq {d : ℕ} (ω : Disorder (Lattice d)) (Γ : State (Lattice d)) :
    IsGibbs ω Γ ↔ HasSummableRows ω ∧ ∀ Λ, averagedGibbsUpdate Λ ω Γ = Γ :=
  isGibbs_iff_average_fixed gibbsUpdate_toMeasure_measurable ω Γ

theorem measurableSet_isGibbs (d : ℕ) :
    MeasurableSet {p : DisorderState d | IsGibbs p.1 p.2} := by
  have : PolishSpace (State (Lattice d)) := state_polish d
  have hGraph : {p : DisorderState d | IsGibbs p.1 p.2} =
      Prod.fst ⁻¹' {ω : Disorder (Lattice d) | HasSummableRows ω} ∩
        ⋂ Λ : Finset (Lattice d), {p : DisorderState d | averagedGibbsUpdate Λ p.1 p.2 = p.2} := by
    ext p
    simp [isGibbs_iff_averagedUpdate_eq]
  rw [hGraph]
  exact (measurable_fst (measurableSet_hasSummableRows d)).inter
    (MeasurableSet.iInter fun Λ => measurableSet_eq_fun
      (averagedGibbsUpdate_measurable Λ) measurable_snd)

theorem isClosed_gibbsStates {d : ℕ} {ω : Disorder (Lattice d)} (hω : HasSummableRows ω) :
    IsClosed {Γ : State (Lattice d) | IsGibbs ω Γ} := by
  have hFiber : {Γ : State (Lattice d) | IsGibbs ω Γ} =
      ⋂ Λ : Finset (Lattice d), {Γ : State (Lattice d) | averagedGibbsUpdate Λ ω Γ = Γ} := by
    ext Γ
    simp [isGibbs_iff_averagedUpdate_eq, hω]
  rw [hFiber]
  exact isClosed_iInter fun Λ => isClosed_eq (averagedGibbsUpdate_continuous Λ hω) continuous_id

theorem isCompact_gibbsStates {d : ℕ} {ω : Disorder (Lattice d)} (hω : HasSummableRows ω) :
    IsCompact {Γ : State (Lattice d) | IsGibbs ω Γ} :=
  (isClosed_gibbsStates hω).isCompact

theorem localExponent_sub_eq_of_eq_off {α : Type} {Λ Λ' : Finset α} (hsub : Λ ⊆ Λ')
    {ω : Disorder α} (hω : HasSummableRows ω) {σ τ : Config α}
    (hAgree : ∀ x, x ∉ Λ → σ x = τ x) :
    localExponent Λ' ω σ - localExponent Λ' ω τ =
      localExponent Λ ω σ - localExponent Λ ω τ := by
  let bond (V : Finset α) (η : Config α) (e : Bond α) :=
    if ∃ x ∈ V, x ∈ e.val then ω (Sum.inl e) * spin η e.val.out.1 * spin η e.val.out.2 else 0
  let field (η : Config α) (x : α) := fieldValue ω x * spin η x
  have hExponent (V : Finset α) (η : Config α) :
      localExponent V ω η = (∑' e, bond V η e) + ∑ x ∈ V, field η x := by
    simp only [localExponent]
    congr 1
  have hSum (V : Finset α) (η : Config α) : Summable (bond V η) := by
    apply Summable.of_norm
    refine (localBondExponent_abs_summable V ω hω η).congr fun e => ?_
    by_cases he : ∃ x ∈ V, x ∈ e.val <;> simp [bond, he, Real.norm_eq_abs]
  have hBond :
      (∑' e, bond Λ' σ e) - (∑' e, bond Λ' τ e) =
        (∑' e, bond Λ σ e) - (∑' e, bond Λ τ e) := by
    rw [← (hSum Λ' σ).tsum_sub (hSum Λ' τ), ← (hSum Λ σ).tsum_sub (hSum Λ τ)]
    apply tsum_congr
    intro e
    by_cases he : ∃ x ∈ Λ, x ∈ e.val
    · have hLarge : ∃ x ∈ Λ', x ∈ e.val := by
        obtain ⟨x, hxΛ, hx⟩ := he
        exact ⟨x, hsub hxΛ, hx⟩
      simp only [bond, he, hLarge, ite_true]
    · have hOutside (x : α) (hx : x ∈ e.val) : x ∉ Λ := fun hxΛ => he ⟨x, hxΛ, hx⟩
      have h1 := hAgree _ (hOutside _ (Sym2.out_fst_mem e.val))
      have h2 := hAgree _ (hOutside _ (Sym2.out_snd_mem e.val))
      by_cases hLarge : ∃ x ∈ Λ', x ∈ e.val <;>
        simp [bond, he, hLarge, spin, h1, h2]
  have hField :
      (∑ x ∈ Λ', field σ x) - (∑ x ∈ Λ', field τ x) =
        (∑ x ∈ Λ, field σ x) - (∑ x ∈ Λ, field τ x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset hsub
    intro x _ hx
    simp [field, spin, hAgree x hx]
  simp only [hExponent, add_sub_add_comm, hBond, hField]

private def nestedConfigEquiv {α : Type} {Λ Λ' : Finset α} (hsub : Λ ⊆ Λ') :
    Config Λ' ≃ Config (Λ' \ Λ : Finset α) × Config Λ where
  toFun s := (fun x => s ⟨x, (Finset.mem_sdiff.mp x.2).1⟩, fun x => s ⟨x, hsub x.2⟩)
  invFun p x :=
    if hx : (x : α) ∈ Λ then p.2 ⟨x, hx⟩ else p.1 ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  left_inv := by
    intro s
    funext x
    by_cases hx : (x : α) ∈ Λ
    · simp only [hx, dite_true]
    · simp only [hx, dite_false]
  right_inv := by
    intro p
    apply Prod.ext
    · funext x
      exact dite_eq_right (Finset.mem_sdiff.mp x.2).2
    · funext x
      exact dite_eq_left x.2

private theorem resample_nested {α : Type} {Λ Λ' : Finset α} (hsub : Λ ⊆ Λ')
    (ζ : Config α) (b : Config (Λ' \ Λ : Finset α)) (a a' : Config Λ) :
    resample Λ a' (resample Λ' ((nestedConfigEquiv hsub).symm (b, a)) ζ) =
      resample Λ' ((nestedConfigEquiv hsub).symm (b, a')) ζ := by
  funext x
  by_cases hx : x ∈ Λ
  · simp [resample, nestedConfigEquiv, hx, hsub hx]
  · by_cases hx' : x ∈ Λ' <;> simp [resample, nestedConfigEquiv, hx, hx']

private theorem normalize_atoms_integral {I X : Type*} [Fintype I] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Nonempty X] (w : I → ℝ≥0) (loc : I → X)
    (hw : ∑ i, w i ≠ 0) (f : X → ℝ) :
    (∫ x, f x ∂((atomicMeasure w loc).normalize : Measure X)) =
      (∑ i, (w i : ℝ) * f (loc i)) / (∑ i, (w i : ℝ)) := by
  have hMeasure : ((atomicMeasure w loc).normalize : Measure X) =
      (∑ i, (w i : ℝ≥0∞))⁻¹ • ∑ i, (w i : ℝ≥0∞) • Measure.dirac (loc i) := by
    ext1 A hA
    rw [normalize_atomicMeasure_apply w loc hw A hA]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    rfl
  have hTerm (i : I) : Integrable f ((w i : ℝ≥0∞) • Measure.dirac (loc i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [hMeasure, integral_smul_measure, integral_finsetSum_measure (fun i _ => hTerm i)]
  have hMass : (∑ i, (w i : ℝ≥0∞)).toReal = ∑ i, (w i : ℝ) := by
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.coe_ne_top)]
    simp only [ENNReal.coe_toReal]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
    hMass, ENNReal.coe_toReal, smul_eq_mul, div_eq_inv_mul]

theorem gibbsUpdate_integral {α : Type} [MeasurableSingletonClass (Config α)]
    (Λ : Finset α) (ω : Disorder α) (ζ : Config α) (f : Config α → ℝ) :
    (∫ x, f x ∂(gibbsUpdate Λ ω ζ : Measure (Config α))) =
      (∑ s : Config Λ, Real.exp (localExponent Λ ω (resample Λ s ζ)) * f (resample Λ s ζ)) /
        (∑ s : Config Λ, Real.exp (localExponent Λ ω (resample Λ s ζ))) := by
  rw [gibbsUpdate_eq_normalize_atoms,
    normalize_atoms_integral _ _ (gibbsWeights_total_ne_zero Λ ω ζ) f]
  simp_rw [gibbsWeights_coe_real]

private theorem nested_normalized_sum {B I : Type*} [Fintype B] [Fintype I]
    (inner outer f : B → I → ℝ) (factor : B → ℝ)
    (hWeights : ∀ b i, outer b i = factor b * inner b i)
    (hPositive : ∀ b, 0 < ∑ i, inner b i) :
    (∑ b, ∑ i, outer b i * ((∑ j, inner b j * f b j) / (∑ j, inner b j))) =
      ∑ b, ∑ i, outer b i * f b i := by
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ i, outer b i * ((∑ j, inner b j * f b j) / (∑ j, inner b j))) =
        (∑ i, outer b i) * ((∑ j, inner b j * f b j) / (∑ j, inner b j)) :=
      (Finset.sum_mul ..).symm
    _ = (factor b * ∑ i, inner b i) * ((∑ j, inner b j * f b j) / (∑ j, inner b j)) := by
      simp_rw [hWeights, Finset.mul_sum]
    _ = factor b * ∑ j, inner b j * f b j := by field_simp [(hPositive b).ne']
    _ = ∑ i, outer b i * f b i := by simp_rw [hWeights, Finset.mul_sum, mul_assoc]

private theorem gibbsUpdate_nested_integral {α : Type} [MeasurableSingletonClass (Config α)]
    {Λ Λ' : Finset α} (hsub : Λ ⊆ Λ') {ω : Disorder α} (hω : HasSummableRows ω)
    (ζ : Config α) (f : Config α → ℝ) :
    (∫ σ, (∫ τ, f τ ∂(gibbsUpdate Λ ω σ : Measure (Config α)))
          ∂(gibbsUpdate Λ' ω ζ : Measure (Config α))) =
      ∫ σ, f σ ∂(gibbsUpdate Λ' ω ζ : Measure (Config α)) := by
  let r (b : Config (Λ' \ Λ : Finset α)) (i : Config Λ) : Config α :=
    resample Λ' ((nestedConfigEquiv hsub).symm (b, i)) ζ
  let inner (b : Config (Λ' \ Λ : Finset α)) (i : Config Λ) :=
    Real.exp (localExponent Λ ω (r b i))
  let outer (b : Config (Λ' \ Λ : Finset α)) (i : Config Λ) :=
    Real.exp (localExponent Λ' ω (r b i))
  let factor (b : Config (Λ' \ Λ : Finset α)) :=
    Real.exp (localExponent Λ' ω (r b (fun _ => false)) -
      localExponent Λ ω (r b (fun _ => false)))
  have hWeights (b) (i) : outer b i = factor b * inner b i := by
    have hOff (x : α) (hx : x ∉ Λ) : r b i x = r b (fun _ => false) x := by
      have hAt : resample Λ (fun _ => false) (r b i) x = r b i x := by
        simp only [resample, dite_eq_right hx]
      exact hAt.symm.trans (congrFun (resample_nested hsub ζ b i (fun _ => false)) x)
    have hDiff := localExponent_sub_eq_of_eq_off hsub hω hOff
    have hExponent : localExponent Λ' ω (r b i) =
        (localExponent Λ' ω (r b (fun _ => false)) -
          localExponent Λ ω (r b (fun _ => false))) + localExponent Λ ω (r b i) := by
      linarith only [hDiff]
    simp only [outer, factor, inner, hExponent, Real.exp_add]
  have hPositive (b) : 0 < ∑ i, inner b i :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hInner (b) (i) :
      (∫ τ, f τ ∂(gibbsUpdate Λ ω (r b i) : Measure (Config α))) =
        (∑ j, inner b j * f (r b j)) / (∑ j, inner b j) := by
    have hResample (j) : resample Λ j (r b i) = r b j := resample_nested hsub ζ b i j
    simpa only [hResample] using gibbsUpdate_integral Λ ω (r b i) f
  have hReindex (g : Config Λ' → ℝ) :
      (∑ s, g s) = ∑ b, ∑ i, g ((nestedConfigEquiv hsub).symm (b, i)) := by
    rw [← (nestedConfigEquiv hsub).symm.sum_comp g]
    exact Fintype.sum_prod_type _
  have hOuter (g : Config α → ℝ) :
      (∫ σ, g σ ∂(gibbsUpdate Λ' ω ζ : Measure (Config α))) =
        (∑ b, ∑ i, outer b i * g (r b i)) / (∑ b, ∑ i, outer b i) := by
    rw [gibbsUpdate_integral]
    simp only [hReindex, outer, r]
  rw [hOuter (fun σ => ∫ τ, f τ ∂(gibbsUpdate Λ ω σ : Measure (Config α))), hOuter f]
  congr 1
  simp only [hInner]
  exact nested_normalized_sum inner outer (fun b i => f (r b i)) factor hWeights hPositive

theorem gibbsUpdate_bind_of_measurable {α : Type} [MeasurableSingletonClass (Config α)]
    {Λ Λ' : Finset α} (hsub : Λ ⊆ Λ') {ω : Disorder α} (hω : HasSummableRows ω)
    (hm : Measurable (fun σ : Config α => (gibbsUpdate Λ ω σ : Measure (Config α))))
    (ζ : Config α) :
    (gibbsUpdate Λ' ω ζ : Measure (Config α)).bind
        (fun σ => (gibbsUpdate Λ ω σ : Measure (Config α))) =
      (gibbsUpdate Λ' ω ζ : Measure (Config α)) := by
  let π : Measure (Config α) := (gibbsUpdate Λ' ω ζ : Measure (Config α))
  let update (σ : Config α) : Measure (Config α) := (gibbsUpdate Λ ω σ : Measure (Config α))
  have hUniv : (π.bind update) univ = 1 := by
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    simp [π]
  ext1 A hA
  have hTop : (π.bind update) A ≠ ∞ :=
    measure_ne_top_of_subset (subset_univ A) (by rw [hUniv]; exact ENNReal.one_ne_top)
  refine (ENNReal.toReal_eq_toReal_iff' hTop
    (measure_ne_top (gibbsUpdate Λ' ω ζ : Measure (Config α)) A)).mp ?_
  change ((π.bind update) A).toReal = (π A).toReal
  have hEvent : Measurable (fun σ => update σ A) := (Measure.measurable_coe hA).comp hm
  have hFinite : ∀ᵐ σ ∂π, update σ A < ∞ :=
    Eventually.of_forall fun σ => measure_lt_top (gibbsUpdate Λ ω σ : Measure (Config α)) A
  rw [Measure.bind_apply hA hm.aemeasurable, ← integral_toReal hEvent.aemeasurable hFinite]
  have hIndicator (μ : Measure (Config α)) :
      (μ A).toReal = ∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂μ :=
    (integral_indicator_one hA).symm
  simp only [hIndicator]
  exact gibbsUpdate_nested_integral hsub hω ζ (A.indicator (fun _ => (1 : ℝ)))

private theorem gibbsUpdate_fixed_toMeasure_measurable {α : Type}
    (Λ : Finset α) (ω : Disorder α)
    (hm : Measurable (fun p : Disorder α × Config α => (gibbsUpdate Λ p.1 p.2 : Measure (Config α)))) :
    Measurable (fun σ : Config α => (gibbsUpdate Λ ω σ : Measure (Config α))) :=
  (fixedUpdateKernel (fun p => gibbsUpdate Λ p.1 p.2) hm ω).measurable

theorem gibbsUpdate_consistent {d : ℕ} {ω : Disorder (Lattice d)} (hω : HasSummableRows ω)
    (Λ Λ' : Finset (Lattice d)) (hsub : Λ ⊆ Λ') (ζ : Config (Lattice d)) :
    (gibbsUpdate Λ' ω ζ : Measure (Config (Lattice d))).bind
        (fun σ => (gibbsUpdate Λ ω σ : Measure (Config (Lattice d)))) =
      (gibbsUpdate Λ' ω ζ : Measure (Config (Lattice d))) :=
  gibbsUpdate_bind_of_measurable hsub hω
    (gibbsUpdate_fixed_toMeasure_measurable Λ ω (gibbsUpdate_toMeasure_measurable Λ)) ζ

private theorem averagedUpdate_gibbsUpdate_of_subset {α : Type}
    [MeasurableSingletonClass (Config α)] {Λ Λ' : Finset α} (hsub : Λ ⊆ Λ')
    {ω : Disorder α} (hω : HasSummableRows ω)
    (hm : Measurable (fun p : Disorder α × Config α => (gibbsUpdate Λ p.1 p.2 : Measure (Config α))))
    (ζ : Config α) :
    averagedUpdate (fun p => gibbsUpdate Λ p.1 p.2) hm ω (gibbsUpdate Λ' ω ζ) =
      gibbsUpdate Λ' ω ζ := by
  apply Subtype.ext
  exact gibbsUpdate_bind_of_measurable hsub hω (gibbsUpdate_fixed_toMeasure_measurable Λ ω hm) ζ

theorem eventually_subset_windowCube {d : ℕ} (Λ : Finset (Lattice d)) :
    ∀ᶠ m in atTop, Λ ⊆ windowCube d m := by
  filter_upwards [eventually_ge_atTop (Λ.sup latticeRadius)] with m hm
  intro x hx
  simp only [windowCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : (x i).natAbs ≤ latticeRadius x :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  have hRadius : latticeRadius x ≤ Λ.sup latticeRadius := Finset.le_sup (f := latticeRadius) hx
  have hBound := hi.trans (hRadius.trans hm)
  omega

theorem isGibbs_of_exhaustion {d : ℕ} {ω : Disorder (Lattice d)} (hω : HasSummableRows ω)
    (ζ : ℕ → Config (Lattice d)) (j : ℕ → ℕ) (Γ : State (Lattice d)) (hj : StrictMono j)
    (hLimit : Tendsto (fun n => gibbsUpdate (windowCube d (j n)) ω (ζ (j n))) atTop (𝓝 Γ)) :
    IsGibbs ω Γ := by
  refine (isGibbs_iff_averagedUpdate_eq ω Γ).mpr ⟨hω, fun Λ => ?_⟩
  have hUpdate :=
    ((averagedGibbsUpdate_continuous Λ hω).tendsto Γ).comp hLimit
  refine tendsto_nhds_unique_of_eventuallyEq hUpdate hLimit ?_
  filter_upwards [hj.tendsto_atTop.eventually (eventually_subset_windowCube Λ)] with n hn
  exact averagedUpdate_gibbsUpdate_of_subset hn hω (gibbsUpdate_toMeasure_measurable Λ) (ζ (j n))

theorem gibbsStates_nonempty {d : ℕ} {ω : Disorder (Lattice d)} (hω : HasSummableRows ω) :
    Set.Nonempty {Γ : State (Lattice d) | IsGibbs ω Γ} := by
  have : PolishSpace (State (Lattice d)) := state_polish d
  obtain ⟨Γ, j, hj, hLimit⟩ := CompactSpace.tendsto_subseq
    (fun n => gibbsUpdate (windowCube d n) ω (fun _ => false))
  exact ⟨Γ, isGibbs_of_exhaustion hω (fun _ _ => false) j Γ hj hLimit⟩

theorem gibbsSpecification (d : ℕ) : GibbsSpecificationClaim d where
  jointlyMeasurable := fun Λ => (gibbsUpdate_measurable Λ).comp measurable_subtype_coe
  quasilocal := fun _ hω Λ => gibbsUpdate_continuous Λ hω
  consistent := fun _ hω Λ Λ' hsub ζ => gibbsUpdate_consistent hω Λ Λ' hsub ζ
  graphMeasurable := measurableSet_isGibbs d
  compactFibers := fun _ hω => ⟨gibbsStates_nonempty hω, isCompact_gibbsStates hω⟩
  exhaustion := fun _ hω => isGibbs_of_exhaustion hω

end

end SpinGlass
