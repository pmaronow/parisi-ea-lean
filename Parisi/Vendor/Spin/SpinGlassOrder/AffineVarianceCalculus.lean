-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical Topology

noncomputable section

section Continuity

variable {S I : Type} [Fintype S] [Fintype I]

theorem continuous_monomialVarianceSlope (sites : I → Finset S) (i : I) :
    Continuous (fun v ↦ monomialVarianceSlope sites v i) := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have : IsProbabilityMeasure (standardGaussianVector I) := by unfold standardGaussianVector; infer_instance
  have hZ : Continuous (fun p : (I → ℝ) × (I → ℝ) ↦ monomialPartition sites p.1 p.2) := by
    unfold monomialPartition monomialExponent
    fun_prop
  have hWeight (σ : Config S) :
      Continuous (fun p : (I → ℝ) × (I → ℝ) ↦ monomialGibbsWeight sites p.1 p.2 σ) := by
    unfold monomialGibbsWeight
    refine Continuous.div ?_ hZ (fun p ↦ (monomialPartition_pos sites p.1 p.2).ne')
    unfold monomialExponent
    fun_prop
  have hMean : Continuous (fun p : (I → ℝ) × (I → ℝ) ↦ meanSpinMonomial sites p.1 p.2 i) := by
    unfold meanSpinMonomial
    exact continuous_finsetSum _ fun σ _ ↦ (hWeight σ).mul continuous_const
  have hCont : Continuous (fun v ↦ ∫ g, (meanSpinMonomial sites v g i) ^ 2 ∂standardGaussianVector I) := by
    apply continuous_iff_continuousAt.2
    intro v
    apply continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
    · exact Eventually.of_forall fun w ↦
        ((hMean.pow 2).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun w ↦ ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_meanSpinMonomial_le_one sites w g i) 2
    · exact integrable_const _
    · exact ae_of_all _ fun g ↦
        ((hMean.pow 2).comp (continuous_id.prodMk continuous_const)).continuousAt
  unfold monomialVarianceSlope
  exact (continuous_const.sub hCont).div_const 2

end Continuity

section FeasibleAffine

variable {I : Type}

private def FeasiblePartials (f : (I → ℝ) → ℝ) (p : (I → ℝ) → I → ℝ) : Prop :=
  ∀ v ∈ varianceDomain I, ∀ i,
    HasDerivWithinAt (fun x ↦ f (Function.update v i x)) (p v i) (Ici 0) (v i)

private theorem update_mem_varianceDomain {v : I → ℝ} (hv : v ∈ varianceDomain I)
    (i : I) {x : ℝ} (hx : 0 ≤ x) : Function.update v i x ∈ varianceDomain I := by
  intro j
  by_cases h : j = i
  · simpa [h] using hx
  · simpa only [Function.update_of_ne h] using hv j

private theorem updateCoordinate_meanValue_lt {f : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
    (hp : FeasiblePartials f p) {v : I → ℝ} (hv : v ∈ varianceDomain I) (i : I)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Icc a b, f (Function.update v i b) - f (Function.update v i a) =
      (b - a) * p (Function.update v i c) i := by
  let g (x : ℝ) := f (Function.update v i x)
  let q (x : ℝ) := p (Function.update v i x) i
  have hD {x : ℝ} (hx : 0 ≤ x) : HasDerivWithinAt g (q x) (Ici 0) x := by
    simpa only [g, q, Function.update_self, Function.update_idem] using
      hp (Function.update v i x) (update_mem_varianceDomain hv i hx) i
  have hC : ContinuousOn g (Icc a b) := fun x hx ↦
    (hD (ha.trans hx.1)).continuousWithinAt.mono (fun _ hy ↦ ha.trans hy.1)
  have hI (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt g (q x) x :=
    (hD (ha.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hx.1))
  obtain ⟨c, hc, hq⟩ := exists_hasDerivAt_eq_slope g q hab hC hI
  refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
  have h := (eq_div_iff (sub_ne_zero.mpr hab.ne')).1 hq
  change p (Function.update v i c) i * (b - a) = _ at h
  linarith

private theorem updateCoordinate_meanValue {f : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
    (hp : FeasiblePartials f p) {v : I → ℝ} (hv : v ∈ varianceDomain I) (i : I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ c, min a b ≤ c ∧ c ≤ max a b ∧
      f (Function.update v i b) - f (Function.update v i a) =
        (b - a) * p (Function.update v i c) i := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, h⟩ := updateCoordinate_meanValue_lt hp hv i ha hab
    exact ⟨c, by simpa only [min_eq_left hab.le] using hc.1,
      by simpa only [max_eq_right hab.le] using hc.2, h⟩
  · exact ⟨a, by simp⟩
  · obtain ⟨c, hc, h⟩ := updateCoordinate_meanValue_lt hp hv i hb hba
    exact ⟨c, by simpa only [min_eq_right hba.le] using hc.1,
      by simpa only [max_eq_left hba.le] using hc.2, by linarith⟩

private theorem updateCoordinate_hasDerivWithinAt {f : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
    (hp : FeasiblePartials f p) {s : Set ℝ} {x a d : ℝ} {v : ℝ → I → ℝ} (i : I)
    (hpi : Continuous (fun w ↦ p w i)) (hv : ContinuousWithinAt v s x)
    (hfeasible : ∀ y ∈ s, v y ∈ varianceDomain I) (ha : 0 ≤ a) (hself : v x i = a)
    (hline : ∀ y ∈ s, 0 ≤ a + (y - x) * d) :
    HasDerivWithinAt (fun y ↦ f (Function.update (v y) i (a + (y - x) * d)) -
      f (Function.update (v y) i a)) (d * p (v x) i) s x := by
  let q (y : ℝ) := a + (y - x) * d
  have hchoice (y : ℝ) : ∃ c, y ∈ s → min a (q y) ≤ c ∧ c ≤ max a (q y) ∧
      f (Function.update (v y) i (q y)) - f (Function.update (v y) i a) =
        (q y - a) * p (Function.update (v y) i c) i := by
    by_cases hy : y ∈ s
    · obtain ⟨c, hc⟩ := updateCoordinate_meanValue hp (hfeasible y hy) i ha (hline y hy)
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨a, fun h ↦ (hy h).elim⟩
  choose c hc using hchoice
  have hq : Tendsto q (𝓝[s] x) (𝓝 a) := by
    have hq' : Continuous q := by unfold q; fun_prop
    have hqLim : Tendsto q (𝓝[s] x) (𝓝 (q x)) :=
      hq'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [q, sub_self, zero_mul, add_zero] using hqLim
  have hmem : ∀ᶠ y in 𝓝[s] x, y ∈ s := self_mem_nhdsWithin
  have hClim : Tendsto c (𝓝[s] x) (𝓝 a) := by
    have hConst : Tendsto (fun _ : ℝ ↦ a) (𝓝[s] x) (𝓝 a) := tendsto_const_nhds
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun y ↦ min a (q y)) _ _ by simpa only [min_self] using hConst.min hq)
      (show Tendsto (fun y ↦ max a (q y)) _ _ by simpa only [max_self] using hConst.max hq)
    · exact hmem.mono fun y hy ↦ (hc y hy).1
    · exact hmem.mono fun y hy ↦ (hc y hy).2.1
  have hUpd : Tendsto (fun y ↦ Function.update (v y) i (c y)) (𝓝[s] x) (𝓝 (v x)) := by
    apply tendsto_pi_nhds.2
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, hself] using hClim
    · simpa only [Function.update_of_ne hj] using tendsto_pi_nhds.1 hv j
  have hLim := (hpi.continuousAt.tendsto.comp hUpd).const_mul d
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply (hLim.mono_left (nhdsWithin_mono x sdiff_subset)).congr'
  filter_upwards [self_mem_nhdsWithin (s := s \ {x}) (a := x)] with y hy
  have hy' : y ≠ x := fun h ↦ hy.2 (mem_singleton_iff.2 h)
  have h := (hc y hy.1).2.2
  rw [slope_def_field]
  simp only [sub_self, zero_mul, add_zero, sub_zero]
  rw [h]
  dsimp only [q, Function.comp_def]
  field_simp [sub_ne_zero.mpr hy']
  ring

private theorem affine_hasDerivWithinAt_of_partials [Fintype I]
    {f : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ} (hp : FeasiblePartials f p)
    (hc : ∀ i, Continuous (fun w ↦ p w i)) (v d : I → ℝ) {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hpos : ∀ y ∈ s, affineVariances v d y ∈ varianceDomain I) :
    HasDerivWithinAt (fun y ↦ f (affineVariances v d y))
      (∑ i, d i * p (affineVariances v d x) i) s x := by
  let b (F : Finset I) (y : ℝ) (i : I) := if i ∈ F then affineVariances v d y i else affineVariances v d x i
  have hBase (F : Finset I) : b F x = affineVariances v d x := by funext i; simp [b]
  have hFeasible (F : Finset I) (y : ℝ) (hy : y ∈ s) : b F y ∈ varianceDomain I := by
    intro i
    by_cases hi : i ∈ F
    · simpa only [b, ite_eq_left hi] using hpos y hy i
    · simpa only [b, ite_eq_right hi] using hpos x hx i
  have hCont (F : Finset I) : Continuous (b F) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ F
    · simp only [b, ite_eq_left hi, affineVariances]; fun_prop
    · simp only [b, ite_eq_right hi, affineVariances]; fun_prop
  have hD (F : Finset I) : HasDerivWithinAt (fun y ↦ f (b F y))
      (∑ i ∈ F, d i * p (affineVariances v d x) i) s x := by
    induction F using Finset.induction_on with
    | empty =>
      simpa only [b, Finset.notMem_empty, ite_false, Finset.sum_empty] using
        (hasDerivWithinAt_const x s (f (affineVariances v d x)))
    | @insert i F hi hF =>
      let a := affineVariances v d x i
      have hself : b F x i = a := congrFun (hBase _) i
      have hline (y : ℝ) (hy : y ∈ s) : 0 ≤ a + (y - x) * d i := by
        have heq : a + (y - x) * d i = affineVariances v d y i := by
          dsimp [a, affineVariances]; ring
        rw [heq]; exact hpos y hy i
      have hincr := updateCoordinate_hasDerivWithinAt hp i (hc i) (hCont F).continuousAt.continuousWithinAt
        (hFeasible F) (hpos x hx i) hself hline
      have H (y : ℝ) : f (b F y) + (f (Function.update (b F y) i (a + (y - x) * d i)) -
          f (Function.update (b F y) i a)) = f (b (insert i F) y) := by
        have hfy : Function.update (b F y) i a = b F y := by
          rw [Function.update_eq_self_iff]; simp [b, hi, a]
        have hiy : Function.update (b F y) i (a + (y - x) * d i) = b (insert i F) y := by
          funext j
          by_cases hj : j = i
          · subst j
            simp only [Function.update_self, b, Finset.mem_insert_self, ite_true, a, affineVariances]
            ring
          · simp [b, Finset.mem_insert, hj]
        rw [hfy, hiy]; ring
      have hSum := hF.add hincr
      have hFct : ((fun y ↦ f (b F y)) + (fun y ↦ f (Function.update (b F y) i (a + (y - x) * d i)) -
          f (Function.update (b F y) i a))) = (fun y ↦ f (b (insert i F) y)) := by
        funext y
        exact H y
      rw [hFct] at hSum
      simpa only [hBase, Finset.sum_insert hi, add_comm] using hSum
  simpa only [b, Finset.mem_univ, ite_true] using hD Finset.univ

end FeasibleAffine

theorem monomialPressure_hasDerivWithinAt_affine {S I : Type} [Fintype S] [Fintype I]
    (sites : I → Finset S) (v d : I → ℝ) {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hpos : ∀ y ∈ s, affineVariances v d y ∈ varianceDomain I) :
    HasDerivWithinAt (fun y ↦ monomialPressure sites (affineVariances v d y))
      (∑ i, d i * monomialVarianceSlope sites (affineVariances v d x) i) s x :=
  affine_hasDerivWithinAt_of_partials
    (fun w hw i ↦ monomialPressure_hasDerivWithinAt_coordinate sites w i (hw i))
    (continuous_monomialVarianceSlope sites) v d hx hpos

def MonomialVarianceConcavity : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (sites : I → Finset S),
    ConcaveOn ℝ (varianceDomain I) (monomialPressure sites)

theorem physicalHeat_of_monomialVarianceConcavity (h : MonomialVarianceConcavity) : PhysicalHeat := by
  intro S I _ _ sites
  refine ⟨h S I sites, fun v hv i ↦ monomialPressure_hasDerivWithinAt_coordinate sites v i (hv i), ?_⟩
  intro v d a b _ hfeasible x hx
  exact monomialPressure_hasDerivWithinAt_affine sites v d hx hfeasible

end

end SpinGlass
