-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Gibbs
public import Parisi.Vendor.Spin.SpinGlassOrder.Truncation
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

theorem state_polish (d : ℕ) : PolishSpace (State (Lattice d)) := by
  let : MetricSpace (State (Lattice d)) := metrizableSpaceMetric _
  have : SecondCountableTopology (State (Lattice d)) :=
    EMetric.secondCountable_of_sigmaCompact _
  exact PolishSpace.mk

private theorem measure_eval_borel {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [HasOuterApproxClosed Ω]
    (s : Set Ω) (hs : MeasurableSet s) :
    @Measurable (ProbabilityMeasure Ω) ℝ≥0∞ (borel _) inferInstance
      (fun μ => (μ : Measure Ω) s) := by
  let : MeasurableSpace (ProbabilityMeasure Ω) := borel _
  have : BorelSpace (ProbabilityMeasure Ω) := ⟨rfl⟩
  change Measurable (fun μ : ProbabilityMeasure Ω => (μ : Measure Ω) s)
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    have h : LowerSemicontinuous (fun μ : ProbabilityMeasure Ω => (μ : Measure Ω) U) :=
      lowerSemicontinuous_iff_le_liminf.mpr fun μ =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hU
    exact h.measurable
  | compl s hs hind =>
    have hcomp (μ : ProbabilityMeasure Ω) : (μ : Measure Ω) sᶜ = 1 - (μ : Measure Ω) s := by
      rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    have hsub := (measurable_const : Measurable (fun _ : ProbabilityMeasure Ω => (1 : ℝ≥0∞))).sub hind
    change Measurable (fun μ : ProbabilityMeasure Ω => 1 - (μ : Measure Ω) s) at hsub
    simpa only [hcomp] using hsub
  | iUnion f hdisjoint hf hind =>
    simp_rw [measure_iUnion hdisjoint hf, ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup fun I => Finset.measurable_fun_sum I fun i _ => hind i

instance state_borelSpace (d : ℕ) : BorelSpace (State (Lattice d)) := by
  let Ω := Config (Lattice d)
  let S := ProbabilityMeasure Ω
  have : PolishSpace S := state_polish d
  refine ⟨le_antisymm ?_ ?_⟩
  · change MeasurableSpace.comap Subtype.val _ ≤ borel S
    exact Measurable.comap_le (Measure.measurable_of_measurable_coe
      (mβ := borel S) (fun μ : S => (μ : Measure Ω))
      (fun s hs => measure_eval_borel s hs))
  · let e : S → ((BoundedContinuousFunction Ω ℝ≥0) → ℝ≥0) := fun μ f => μ.toWeakDualBCNN f
    let eval : WeakDual ℝ≥0 (BoundedContinuousFunction Ω ℝ≥0) → ((BoundedContinuousFunction Ω ℝ≥0) → ℝ≥0) := fun u f => u f
    have htop : (inferInstance : TopologicalSpace S) = Pi.topologicalSpace.induced e := by
      change TopologicalSpace.induced (ProbabilityMeasure.toFiniteMeasure (Ω := Ω))
        (TopologicalSpace.induced (FiniteMeasure.toWeakDualBCNN (Ω := Ω))
          (TopologicalSpace.induced eval Pi.topologicalSpace)) = _
      rw [induced_compose, induced_compose]
      rfl
    have hpi := pi_eq_generateFrom
      (A := fun _ : BoundedContinuousFunction Ω ℝ≥0 => ℝ≥0)
    have hsub := htop.trans
      ((congrArg (fun topology => topology.induced e) hpi).trans induced_generateFrom_eq)
    rw [borel_eq_generateFrom_of_subbasis hsub]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨_, ⟨U, I, hU, rfl⟩, rfl⟩
    have hm : Measurable e := measurable_pi_iff.mpr fun f =>
      ((Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
        measurable_subtype_coe).ennreal_toNNReal
    exact hm (MeasurableSet.pi I.countable_toSet (fun f hf => (hU f hf).measurableSet))

theorem periodicSubsequenceOfTightness {d : ℕ}
    {Ks : ∀ n, Torus d n → ℝ} {t γ : ℝ}
    (hTight : IsTightMeasureSet (Set.range (fun n => torusJointLaw (Ks n) t γ))) :
    ∃ j L, TorusSubsequenceConverges Ks t γ j L := by
  let laws : ℕ → JointLaw d := fun n => ⟨torusJointLaw (Ks n) t γ, inferInstance⟩
  have hset : IsTightMeasureSet {((L : JointLaw d) : Measure (DisorderState d)) |
      L ∈ Set.range laws} := by
    convert hTight using 1
    ext μ
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨laws n, ⟨n, rfl⟩, rfl⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet hset
  have hInst : PolishSpace (State (Lattice d)) := state_polish d
  obtain ⟨L, -, j, hj, hconv⟩ :=
    hcompact.tendsto_subseq (x := laws) fun n => subset_closure ⟨n, rfl⟩
  exact ⟨j, L, hj, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv⟩

private theorem centeredGaussian_uniform_tail (V : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ v : ℝ≥0, v ≤ V → (gaussianReal 0 v) (Icc (-R) R)ᶜ ≤ ε := by
  obtain ⟨C, hC, htail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1)) ε hε
  obtain ⟨M, hM⟩ := hC.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Real.sqrt V * max M 0, fun v hv => ?_⟩
  let c := Real.sqrt (v : ℝ)
  have hGaussian : gaussianReal 0 v = (gaussianReal 0 1).map (c * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.sq_sqrt v.coe_nonneg).symm
  have hScale : Measurable (fun x : ℝ => c * x) := by fun_prop
  rw [hGaussian, Measure.map_apply hScale measurableSet_Icc.compl]
  refine (measure_mono ?_).trans (htail _ (Set.mem_singleton _))
  intro x hx hxC
  apply hx
  have hMx : |x| ≤ max M 0 := by
    have := hM hxC
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact this.trans (le_max_left ..)
  have hbound : |c * x| ≤ Real.sqrt V * max M 0 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hv)) hMx
      (abs_nonneg _) (Real.sqrt_nonneg _)
  exact abs_le.mp hbound

private noncomputable def torusCoordinateVariance {d n : ℕ} (K : Torus d n → ℝ) (t γ : ℝ) :
    Bond (Lattice d) ⊕ Lattice d → ℝ≥0
  | Sum.inl e =>
    let e' := Sym2.map (residue n) e.val
    if e'.IsDiag then 0 else (t * K (e'.out.2 - e'.out.1)).toNNReal
  | Sum.inr _ => γ.toNNReal

private theorem torusCoordinateLaw {d n : ℕ} (K : Torus d n → ℝ) (t γ : ℝ)
    (i : Bond (Lattice d) ⊕ Lattice d) :
    (torusJointLaw K t γ).map (fun x => x.1 i) = gaussianReal 0 (torusCoordinateVariance K t γ i) := by
  have hEval : Measurable (fun x : DisorderState d => x.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  rw [torusJointLaw, Measure.map_map hEval torusJointLaw_map_measurable]
  cases i with
  | inr x =>
    change (disorderLaw K t γ).map (fun ω => ω (Sum.inr (residue n x))) = gaussianReal 0 γ.toNNReal
    rw [disorderLaw, Measure.infinitePi_map_eval]
  | inl e =>
    let b := Sym2.map (residue n) e.val
    by_cases hb : b.IsDiag
    · change (disorderLaw K t γ).map (fun ω => bondValue ω b) =
        gaussianReal 0 (if b.IsDiag then 0 else (t * K (b.out.2 - b.out.1)).toNNReal)
      simp [bondValue, hb, gaussianReal_zero_var, Measure.map_const]
    · change (disorderLaw K t γ).map (fun ω => bondValue ω b) =
        gaussianReal 0 (if b.IsDiag then 0 else (t * K (b.out.2 - b.out.1)).toNNReal)
      simp only [bondValue, hb, not_false_eq_true, dite_true, ite_false]
      rw [disorderLaw, Measure.infinitePi_map_eval]

private theorem torusCoordinateVariance_le {d n : ℕ} {K : Torus d n → ℝ} (hK : IsKernel K)
    {t γ : ℝ} (ht : 0 ≤ t) (i : Bond (Lattice d) ⊕ Lattice d) :
    torusCoordinateVariance K t γ i ≤ max t.toNNReal γ.toNNReal := by
  have hKle (z : Torus d n) : K z ≤ 1 := by
    have hsum := hK.2.2.2.2
    rw [tsum_fintype] at hsum
    rw [← hsum]
    exact Finset.single_le_sum (fun x _ => hK.1 x) (Finset.mem_univ z)
  cases i with
  | inr x => exact le_max_right ..
  | inl e =>
    simp only [torusCoordinateVariance]
    split
    · exact (zero_le : (0 : ℝ≥0) ≤ _)
    · exact (Real.toNNReal_mono (mul_le_of_le_one_right ht (hKle _))).trans (le_max_left ..)

theorem torusJointLaw_tight {d : ℕ} {K : Lattice d → ℝ} {Ks : ∀ n, Torus d n → ℝ}
    {t γ : ℝ} (ht : 0 ≤ t) (hKs : IsAdmissible K Ks) :
    IsTightMeasureSet (Set.range (fun n => torusJointLaw (Ks n) t γ)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hKs.1
  let I := Bond (Lattice d) ⊕ Lattice d
  have hV (i : I) : ∃ V : ℝ≥0, ∀ n, torusCoordinateVariance (Ks n) t γ i ≤ V := by
    let variance n := torusCoordinateVariance (Ks n) t γ i
    refine ⟨max (max t.toNNReal γ.toNNReal) ((Finset.range N).sup variance), fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (torusCoordinateVariance_le (hN n hn) ht i).trans (le_max_left ..)
    · exact (Finset.le_sup (f := variance) (Finset.mem_range.mpr (lt_of_not_ge hn))).trans
        (le_max_right ..)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' I
  have hIntervals (i : I) : ∃ R : ℝ, ∀ n,
      (torusJointLaw (Ks n) t γ) ((fun x => x.1 i) ⁻¹' (Icc (-R) R)ᶜ) ≤ δ i := by
    obtain ⟨V, hV⟩ := hV i
    obtain ⟨R, hR⟩ := centeredGaussian_uniform_tail V (hδ i).bot_lt
    refine ⟨R, fun n => ?_⟩
    have hEval : Measurable (fun x : DisorderState d => x.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    rw [← Measure.map_apply hEval measurableSet_Icc.compl, torusCoordinateLaw]
    exact hR _ (hV n)
  choose R hR using hIntervals
  let intervals : I → Set ℝ := fun i => Icc (-(R i)) (R i)
  let box : Set (DisorderState d) := (Set.pi Set.univ intervals) ×ˢ Set.univ
  refine ⟨box, (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub : boxᶜ ⊆ ⋃ i : I, (fun x : DisorderState d => x.1 i) ⁻¹' (intervals i)ᶜ := by
    intro x hx
    by_contra h
    apply hx
    exact ⟨fun i _ => by
      by_contra hi
      exact h (Set.mem_iUnion.mpr ⟨i, hi⟩), Set.mem_univ _⟩
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun i => hR i n).trans hδsum.le))

theorem periodicLimit_exists_for {d : ℕ} {K : Lattice d → ℝ} {Ks : ∀ n, Torus d n → ℝ}
    {t γ : ℝ} (ht : 0 ≤ t) (hKs : IsAdmissible K Ks) :
    ∃ L, IsPeriodicLimit K t γ L := by
  obtain ⟨j, L, hj, hc⟩ := periodicSubsequenceOfTightness (torusJointLaw_tight ht hKs)
  exact ⟨L, Ks, hKs, j, hj, hc⟩

theorem periodicLimit_exists {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    (hK : IsKernel K) (hSum : Summable (fun z => Real.sqrt (K z))) (ht : 0 ≤ t) :
    ∃ L, IsPeriodicLimit K t γ L := by
  obtain ⟨_, hKs⟩ := exists_admissible hK hSum
  exact periodicLimit_exists_for ht hKs

theorem conditionalGibbsSupport {d : ℕ} {L : JointLaw d}
    {K : Lattice d → ℝ} {t γ : ℝ}
    (hGraph : MeasurableSet {x : DisorderState d | IsGibbs x.1 x.2})
    (hMarginal : (L : Measure (DisorderState d)).map Prod.fst = disorderLaw K t γ)
    (hSupport : ∀ᵐ x ∂(L : Measure (DisorderState d)), IsGibbs x.1 x.2) :
    ∃ κ : Kernel (Disorder (Lattice d)) (State (Lattice d)), ∃ _ : IsMarkovKernel κ,
      (disorderLaw K t γ) ⊗ₘ κ = (L : Measure (DisorderState d)) ∧
      ∀ᵐ ω ∂disorderLaw K t γ, ∀ᵐ Γ ∂κ ω, IsGibbs ω Γ := by
  have : PolishSpace (State (Lattice d)) := state_polish d
  let μ : Measure (DisorderState d) := L
  let κ := μ.condKernel
  have hκ : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel μ.condKernel)
  have hLaw : (disorderLaw K t γ) ⊗ₘ κ = μ := by
    rw [← hMarginal]
    exact μ.disintegrate κ
  exact ⟨κ, hκ, hLaw, (Measure.ae_compProd_iff hGraph).mp (hLaw.symm ▸ hSupport)⟩

end SpinGlass
