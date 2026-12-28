-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Gibbs
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal ProbabilityTheory Topology

noncomputable section

def replicaStateKernel (d k : ℕ) : Kernel (State (Lattice d)) (Fin k → Config (Lattice d)) := by
  let laws (Γ : State (Lattice d)) := Measure.pi (fun _ : Fin k => (Γ : Measure (Config (Lattice d))))
  refine ⟨laws, ?_⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [laws, Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Measure.measurable_coe (show MeasurableSet (s i) from hs i (mem_univ i))).comp measurable_subtype_coe

instance replicaStateKernel_isMarkov (d k : ℕ) : IsMarkovKernel (replicaStateKernel d k) := by
  constructor
  intro Γ
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin k => (Γ : Measure (Config (Lattice d)))))
  infer_instance

def sampledReplicas {d : ℕ} (L : JointLaw d) (k : ℕ) :
    Measure (DisorderState d × (Fin k → Config (Lattice d))) :=
  (L : Measure (DisorderState d)) ⊗ₘ (replicaStateKernel d k).comap Prod.snd measurable_snd

instance sampledReplicas_isProbability {d : ℕ} (L : JointLaw d) (k : ℕ) :
    IsProbabilityMeasure (sampledReplicas L k) := by
  unfold sampledReplicas
  infer_instance

theorem replicaExpectation_eq_integral {d k : ℕ} (L : JointLaw d)
    (f : Disorder (Lattice d) → (Fin k → Config (Lattice d)) → ℝ)
    (hf : Integrable (fun p : DisorderState d × (Fin k → Config (Lattice d)) => f p.1.1 p.2)
      (sampledReplicas L k)) :
    replicaExpectation L f = ∫ p, f p.1.1 p.2 ∂sampledReplicas L k := by
  rw [sampledReplicas, Measure.integral_compProd hf]
  rfl

@[fun_prop] theorem spin_measurable {α : Type} (x : α) :
    Measurable (fun σ : Config α => spin σ x) :=
  (Measurable.of_discrete : Measurable (fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (measurable_pi_apply x)

@[simp] theorem abs_spin {α : Type} (σ : Config α) (x : α) : |spin σ x| = 1 := by
  cases hx : σ x <;> simp [spin, hx]

theorem abs_windowOverlap_le_one {α : Type} (W : Finset α) (σ τ : Config α) :
    |windowOverlap W σ τ| ≤ 1 := by
  by_cases h : W.card = 0
  · simp [windowOverlap, h]
  have hCard : |(W.card : ℝ)| = W.card := abs_of_nonneg (Nat.cast_nonneg _)
  rw [windowOverlap, abs_div, hCard,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)), one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])

@[fun_prop] theorem windowOverlap_uncurried_measurable {α : Type} (W : Finset α) :
    Measurable (fun p : Config α × Config α => windowOverlap W p.1 p.2) := by
  simp only [windowOverlap]
  fun_prop

def sampledWindow {d : ℕ} (W : Finset (Lattice d))
    (p : DisorderState d × (Fin 2 → Config (Lattice d))) : ℝ :=
  windowOverlap W (p.2 0) (p.2 1)

private theorem sampledWindow_measurable {d : ℕ} (W : Finset (Lattice d)) :
    Measurable (sampledWindow W) := by
  have hPair : Measurable (fun p : DisorderState d × (Fin 2 → Config (Lattice d)) =>
      (p.2 0, p.2 1)) :=
    ((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd)
  exact (windowOverlap_uncurried_measurable W).comp hPair

theorem windowOverlapVariance_eq_variance {d : ℕ} (L : JointLaw d) (W : Finset (Lattice d)) :
    windowOverlapVariance L W = variance (sampledWindow W) (sampledReplicas L 2) := by
  have hBound : ∀ p, ‖sampledWindow W p‖ ≤ 1 := fun p =>
    abs_windowOverlap_le_one W (p.2 0) (p.2 1)
  have hLp : MemLp (sampledWindow W) 2 (sampledReplicas L 2) :=
    MemLp.of_bound (sampledWindow_measurable W).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hBound)
  have h1 := hLp.integrable (by norm_num)
  have h2 : Integrable (fun p => (sampledWindow W p) ^ 2) (sampledReplicas L 2) := by
    apply Integrable.of_bound ((sampledWindow_measurable W).pow_const 2).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun p => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hBound p)
  rw [variance_eq_sub hLp]
  unfold windowOverlapVariance
  rw [replicaExpectation_eq_integral L _ h2, replicaExpectation_eq_integral L _ h1]
  rfl

theorem windowOverlapVariance_mem_Icc {d : ℕ} (L : JointLaw d) (W : Finset (Lattice d)) :
    windowOverlapVariance L W ∈ Set.Icc (0 : ℝ) 1 := by
  rw [windowOverlapVariance_eq_variance]
  refine ⟨variance_nonneg _ _, ?_⟩
  have hBound : ∀ᵐ p ∂sampledReplicas L 2, sampledWindow W p ∈ Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall fun p => abs_le.mp (abs_windowOverlap_le_one W (p.2 0) (p.2 1))
  simpa using (variance_le_sq_of_bounded hBound (sampledWindow_measurable W).aemeasurable)

private theorem cylinderProbability_continuous {d : ℕ} (W : Finset (Lattice d)) (s : Config W) :
    Continuous (fun Γ : State (Lattice d) =>
      ((Γ : Measure (Config (Lattice d))) (W.restrict ⁻¹' {s})).toReal) := by
  let restrict : Config (Lattice d) → Config W := W.restrict
  have hRestrict : Continuous restrict := W.continuous_restrict
  have hSingleton : IsClopen ({s} : Set (Config W)) :=
    ⟨isClosed_singleton, isOpen_discrete _⟩
  have hC := hSingleton.preimage hRestrict
  rw [continuous_iff_continuousAt]
  intro Γ
  have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (μ := Γ) tendsto_id hC
  exact (NNReal.continuous_coe.tendsto _).comp h

private theorem continuous_stateReplicaExpectation {d k : ℕ}
    {f : (Fin k → Config (Lattice d)) → ℝ} (hf : IsReplicaCylinder f) :
    Continuous (fun Γ : State (Lattice d) => stateReplicaExpectation Γ f) := by
  obtain ⟨W, hW⟩ := hf
  let r : (Fin k → Config (Lattice d)) → (Fin k → Config W) := fun σ i => W.restrict (σ i)
  let f' : (Fin k → Config W) → ℝ := fun s => f (fun i => resample W (s i) (fun _ => false))
  have hf' : f = f' ∘ r := by
    funext σ
    apply hW
    intro i x hx
    simp [r, resample, hx]
  have hr : Measurable r :=
    measurable_pi_iff.mpr fun i => W.measurable_restrict.comp (measurable_pi_apply i)
  have hEval (Γ : State (Lattice d)) : stateReplicaExpectation Γ f =
      ∑ s : Fin k → Config W,
        (∏ i, ((Γ : Measure (Config (Lattice d))) (W.restrict ⁻¹' {s i})).toReal) * f' s := by
    rw [stateReplicaExpectation, hf']
    change (∫ σ, f' (r σ) ∂Measure.pi (fun _ : Fin k => (Γ : Measure (Config (Lattice d))))) = _
    have hMeas : Measurable f' := Measurable.of_discrete
    rw [← integral_map hr.aemeasurable hMeas.stronglyMeasurable.aestronglyMeasurable]
    have hMap : (Measure.pi (fun _ : Fin k => (Γ : Measure (Config (Lattice d))))).map r =
        Measure.pi (fun _ : Fin k => (Γ : Measure (Config (Lattice d))).map W.restrict) :=
      Measure.pi_map_pi (fun _ => W.measurable_restrict.aemeasurable)
    rw [hMap, integral_fintype Integrable.of_finite]
    simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
      Measure.map_apply W.measurable_restrict (MeasurableSet.singleton _), smul_eq_mul]
  simp_rw [hEval]
  exact continuous_finsetSum _ fun s _ =>
    (continuous_finsetProd _ fun i _ => cylinderProbability_continuous W (s i)).mul_const _

theorem replicaCylinderConverges {d k : ℕ} {Ks : ∀ n, Torus d n → ℝ} {t γ : ℝ}
    {j : ℕ → ℕ} {L : JointLaw d} (h : TorusSubsequenceConverges Ks t γ j L)
    {f : (Fin k → Config (Lattice d)) → ℝ} (hf : IsReplicaCylinder f) :
    Tendsto (fun m => ∫ x, stateReplicaExpectation x.2 f
      ∂torusJointLaw (Ks (j m)) t γ) atTop
      (𝓝 (replicaExpectation L (fun _ => f))) := by
  let testState : BoundedContinuousFunction (State (Lattice d)) ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨(fun Γ => stateReplicaExpectation Γ f), continuous_stateReplicaExpectation hf⟩
  let testJoint : BoundedContinuousFunction (DisorderState d) ℝ :=
    testState.compContinuous ⟨Prod.snd, continuous_snd⟩
  exact h.2 testJoint

end

end SpinGlass
