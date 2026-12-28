-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.PeriodicLimits
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal Topology

noncomputable section

def translateBond {α : Type} [AddGroup α] (z : α) : Bond α ≃ Bond α where
  toFun e := ⟨e.val.map (· + z), fun h => e.property ((Sym2.isDiag_map (Equiv.addRight z).injective).mp h)⟩
  invFun e := ⟨e.val.map (· + -z), fun h =>
    e.property ((Sym2.isDiag_map (Equiv.addRight (-z)).injective).mp h)⟩
  left_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map, add_assoc, Sym2.map_id']
  right_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map, add_assoc, Sym2.map_id']

def translateCoordinates {α : Type} [AddGroup α] (z : α) : (Bond α ⊕ α) ≃ (Bond α ⊕ α) :=
  Equiv.sumCongr (translateBond z) (Equiv.addRight z)

def translateDisorder {α : Type} [AddGroup α] (z : α) (ω : Disorder α) : Disorder α :=
  fun i => ω (translateCoordinates z i)

def translateSpins {α : Type} [AddGroup α] (z : α) : Config α ≃ Config α where
  toFun σ x := σ (x + z)
  invFun σ x := σ (x + -z)
  left_inv σ := by funext x; simp [add_assoc]
  right_inv σ := by funext x; simp [add_assoc]

private theorem continuous_translateSpins {α : Type} [AddGroup α] (z : α) :
    Continuous (translateSpins z) :=
  continuous_pi fun x => continuous_apply (x + z)

private theorem measurable_translateSpins {α : Type} [AddGroup α] (z : α) :
    Measurable (translateSpins z) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)

theorem measurable_translateDisorder {α : Type} [AddGroup α] (z : α) :
    Measurable (translateDisorder z) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (translateCoordinates z i)

theorem bondValue_translateDisorder {α : Type} [AddGroup α]
    (z : α) (ω : Disorder α) (e : Sym2 α) :
    bondValue (translateDisorder z ω) e = bondValue ω (e.map (· + z)) := by
  have hdiag : (e.map (· + z)).IsDiag ↔ e.IsDiag :=
    Sym2.isDiag_map (Equiv.addRight z).injective
  by_cases h : e.IsDiag
  · simp [bondValue, hdiag, h]
  · simp only [bondValue, hdiag, h, not_false_eq_true, dite_true]
    rfl

private theorem shiftDisorder_eq_translate {d : ℕ} (z : Lattice d) :
    shiftDisorder z = translateDisorder z := by
  funext ω i
  cases i with
  | inl e =>
    have hne : ¬(e.val.map (· + z)).IsDiag :=
      fun h => e.property ((Sym2.isDiag_map (Equiv.addRight z).injective).mp h)
    simp only [shiftDisorder, bondValue, hne, not_false_eq_true, dite_true]
    rfl
  | inr x => rfl

theorem continuous_shiftJoint {d : ℕ} (z : Lattice d) : Continuous (shiftJoint z) := by
  have hd : Continuous (shiftDisorder z) := by
    rw [shiftDisorder_eq_translate]
    exact continuous_pi fun i => continuous_apply (translateCoordinates z i)
  exact (hd.comp continuous_fst).prodMk
    ((ProbabilityMeasure.continuous_map (continuous_translateSpins z)).comp continuous_snd)

private theorem translatedBond_endpoints {α : Type} [AddGroup α] (z : α) (e : Bond α) :
    (translateBond z e).val.out.1 = e.val.out.1 + z ∧
      (translateBond z e).val.out.2 = e.val.out.2 + z ∨
    (translateBond z e).val.out.1 = e.val.out.2 + z ∧
      (translateBond z e).val.out.2 = e.val.out.1 + z := by
  apply Sym2.eq_iff.mp
  calc
    Sym2.mk (translateBond z e).val.out.1 (translateBond z e).val.out.2 =
        (translateBond z e).val := Quot.out_eq _
    _ = e.val.map (· + z) := rfl
    _ = Sym2.mk (e.val.out.1 + z) (e.val.out.2 + z) :=
      (congrArg (Sym2.map (· + z)) (Quot.out_eq e.val)).symm

private def disorderVariance {α : Type} [AddGroup α] (K : α → ℝ) (t γ : ℝ) :
    Bond α ⊕ α → ℝ≥0 := fun i => Real.toNNReal <| match i with
  | Sum.inl e => t * K (e.val.out.2 - e.val.out.1)
  | Sum.inr _ => γ

private theorem translate_preserves_variance {α : Type} [AddCommGroup α]
    (K : α → ℝ) (hEven : ∀ x, K (-x) = K x) (t γ : ℝ) (z : α) (i : Bond α ⊕ α) :
    disorderVariance K t γ (translateCoordinates z i) = disorderVariance K t γ i := by
  cases i with
  | inl e =>
    change (t * K ((translateBond z e).val.out.2 - (translateBond z e).val.out.1)).toNNReal =
      (t * K (e.val.out.2 - e.val.out.1)).toNNReal
    rcases translatedBond_endpoints z e with h | h
    · rw [h.1, h.2, add_sub_add_right_eq_sub]
    · rw [h.1, h.2, add_sub_add_right_eq_sub, ← neg_sub e.val.out.2 e.val.out.1, hEven]
  | inr x => rfl

theorem disorderLaw_translate {α : Type} [AddCommGroup α]
    (K : α → ℝ) (hEven : ∀ x, K (-x) = K x) (t γ : ℝ) (z : α) :
    (disorderLaw K t γ).map (translateDisorder z) = disorderLaw K t γ := by
  change (Measure.infinitePi (fun i => gaussianReal 0 (disorderVariance K t γ i))).map
    (fun ω i => ω (translateCoordinates z i)) =
      Measure.infinitePi (fun i => gaussianReal 0 (disorderVariance K t γ i))
  rw [Measure.map_infinitePi_infinitePi_of_inj (translateCoordinates z).injective]
  simp_rw [translate_preserves_variance K hEven t γ z]

theorem unorderedExponent_translate {V : Type} [AddGroup V] [Fintype V] [Fintype (Bond V)] (z : V)
    (ω : Disorder V) (σ : Config V) :
    (∑ e : Bond V, translateDisorder z ω (Sum.inl e) *
      spin (translateSpins z σ) e.val.out.1 * spin (translateSpins z σ) e.val.out.2) +
      (∑ x : V, fieldValue (translateDisorder z ω) x * spin (translateSpins z σ) x) =
    (∑ e : Bond V, ω (Sum.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2) +
      (∑ x : V, fieldValue ω x * spin σ x) := by
  let bonds (e : Bond V) :=
    ω (Sum.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2
  let fields (x : V) := fieldValue ω x * spin σ x
  change _ = (∑ e, bonds e) + ∑ x, fields x
  congr 1
  · calc
      _ = ∑ e, bonds (translateBond z e) := by
        apply Finset.sum_congr rfl
        intro e _
        change ω (Sum.inl (translateBond z e)) *
          spin σ (e.val.out.1 + z) * spin σ (e.val.out.2 + z) = _
        rcases translatedBond_endpoints z e with h | h
        · simp [bonds, h.1, h.2]
        · simp only [bonds, h.1, h.2]
          ring
      _ = _ := (translateBond z).sum_comp bonds
  · exact Equiv.sum_comp (Equiv.addRight z) fields

private theorem torusExponent_translate {d n : ℕ} (z : Torus d n)
    (ω : Disorder (Torus d n)) (σ : Config (Torus d n)) :
    torusExponent (translateDisorder z ω) (translateSpins z σ) = torusExponent ω σ := by
  simpa only [torusExponent] using unorderedExponent_translate z ω σ

private theorem residue_add {d : ℕ} (n : ℕ) (x z : Lattice d) :
    residue n (x + z) = residue n x + residue n z := by
  funext i
  simp [residue]

private theorem repeatedGibbs_translate {d n : ℕ} (z : Lattice d)
    (ω : Disorder (Torus d n)) :
    (repeatedGibbs ω).map (translateSpins z) =
      repeatedGibbs (translateDisorder (residue n z) ω) := by
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro A hA
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.map_apply' _ (measurable_translateSpins z).aemeasurable hA,
    repeatedGibbs_apply _ _ ((measurable_translateSpins z) hA),
    repeatedGibbs_apply _ _ hA]
  let τ := residue n z
  let weight (σ : Config (Torus d n)) :=
    ENNReal.ofReal (Real.exp (torusExponent (translateDisorder τ ω) σ))
  have hweight (σ : Config (Torus d n)) :
      weight (translateSpins τ σ) = ENNReal.ofReal (Real.exp (torusExponent ω σ)) := by
    simp only [weight, torusExponent_translate]
  have hmass : (∑ σ, weight σ) = ∑ σ, ENNReal.ofReal (Real.exp (torusExponent ω σ)) := by
    rw [← (translateSpins τ).sum_comp weight]
    simp_rw [hweight]
  change _ = (∑ σ, weight σ)⁻¹ * _
  rw [hmass]
  congr 1
  let term (σ : Config (Torus d n)) : ℝ≥0∞ :=
    weight σ * A.indicator (fun _ => (1 : ℝ≥0∞)) (fun x => σ (residue n x))
  change _ = ∑ σ, term σ
  rw [← (translateSpins τ).sum_comp term]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [term, hweight, Set.indicator_apply, Set.mem_preimage]
  have hlift : translateSpins z (fun x => σ (residue n x)) =
      fun x => translateSpins τ σ (residue n x) := by
    funext x
    apply congrArg σ
    exact residue_add n x z
  rw [hlift]

private theorem bondValue_repeatDisorder {d n : ℕ}
    (ω : Disorder (Torus d n)) (e : Sym2 (Lattice d)) :
    bondValue (repeatDisorder ω) e = bondValue ω (e.map (residue n)) := by
  by_cases h : e.IsDiag
  · have hmap := h.map (f := residue n)
    simp [bondValue, h, hmap]
  · simp only [bondValue, h, not_false_eq_true, dite_true]
    rfl

private theorem repeatDisorder_translate {d n : ℕ} (z : Lattice d)
    (ω : Disorder (Torus d n)) :
    shiftDisorder z (repeatDisorder ω) =
      repeatDisorder (translateDisorder (residue n z) ω) := by
  funext i
  cases i with
  | inl e =>
    change bondValue (repeatDisorder ω) (e.val.map (· + z)) =
      bondValue (translateDisorder (residue n z) ω) (e.val.map (residue n))
    rw [bondValue_repeatDisorder, bondValue_translateDisorder, Sym2.map_map, Sym2.map_map]
    have h : (residue n ∘ (· + z)) = ((· + residue n z) ∘ residue n) :=
      funext fun x => residue_add n x z
    rw [h]
  | inr x =>
    change ω (Sum.inr (residue n (x + z))) = ω (Sum.inr (residue n x + residue n z))
    rw [residue_add]

theorem torusJointLaw_stationary {d n : ℕ} {B : Torus d n → ℝ} (hEven : ∀ z, B (-z) = B z)
    (t γ : ℝ) (z : Lattice d) :
    (torusJointLaw B t γ).map (shiftJoint z) = torusJointLaw B t γ := by
  let lift (ω : Disorder (Torus d n)) := (repeatDisorder ω, repeatedGibbs ω)
  have hlift : Measurable lift := torusJointLaw_map_measurable
  have hshift : Measurable (shiftJoint z) := (continuous_shiftJoint z).measurable
  have htranslate : Measurable (translateDisorder (residue n z)) := measurable_translateDisorder _
  have hcomm : shiftJoint z ∘ lift = lift ∘ translateDisorder (residue n z) := by
    funext ω
    exact Prod.ext (repeatDisorder_translate z ω) (repeatedGibbs_translate z ω)
  change ((disorderLaw B t γ).map lift).map (shiftJoint z) = (disorderLaw B t γ).map lift
  rw [Measure.map_map hshift hlift, hcomm, ← Measure.map_map hlift htranslate,
    disorderLaw_translate B hEven t γ (residue n z)]

theorem periodicLimit_stationary {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    {L : JointLaw d} (hL : IsPeriodicLimit K t γ L) (z : Lattice d) :
    (L : Measure (DisorderState d)).map (shiftJoint z) = L := by
  obtain ⟨Ks, hKs, j, hj, hconv⟩ := hL
  let laws : ℕ → JointLaw d := fun m => ⟨torusJointLaw (Ks (j m)) t γ, inferInstance⟩
  have hweak : Tendsto laws atTop (𝓝 L) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hconv
  have hmap : Tendsto (fun m => (laws m).map (shiftJoint z)) atTop
      (𝓝 (L.map (shiftJoint z))) :=
    ((ProbabilityMeasure.continuous_map (continuous_shiftJoint z)).tendsto L).comp hweak
  have heq : (fun m => (laws m).map (shiftJoint z)) =ᶠ[atTop] laws := by
    filter_upwards [hj.tendsto_atTop.eventually hKs.1] with m hm
    apply Subtype.ext
    exact torusJointLaw_stationary hm.2.2.1 t γ z
  have : PolishSpace (State (Lattice d)) := state_polish d
  let : MetricSpace (DisorderState d) := TopologicalSpace.metrizableSpaceMetric _
  exact congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique hmap (hweak.congr' heq.symm))

private abbrev DisorderIndex (d : ℕ) := Bond (Lattice d) ⊕ Lattice d

private def coordinateSites {d : ℕ} : DisorderIndex d → Finset (Lattice d)
  | Sum.inl e => {e.val.out.1, e.val.out.2}
  | Sum.inr x => {x}

private def supportSites {d : ℕ} (I : Finset (DisorderIndex d)) : Finset (Lattice d) :=
  I.biUnion coordinateSites

private theorem coordinateSites_subset {d : ℕ} {I : Finset (DisorderIndex d)} {i : DisorderIndex d}
    (hi : i ∈ I) : coordinateSites i ⊆ supportSites I :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨i, hi, hx⟩

private theorem mk_out_eq {α : Type} (e : Sym2 α) : Sym2.mk e.out.1 e.out.2 = e :=
  Quot.out_eq e

private theorem map_out_eq {α β : Type} (f : α → β) (e : Sym2 α) :
    e.map f = Sym2.mk (f e.out.1) (f e.out.2) :=
  (congrArg (Sym2.map f) (Quot.out_eq e)).symm

private theorem liftedBond_not_diag {d n : ℕ} {I : Finset (DisorderIndex d)}
    (hRes : Set.InjOn (residue n) (supportSites I : Set (Lattice d))) {e : Bond (Lattice d)}
    (he : (Sum.inl e : DisorderIndex d) ∈ I) : ¬(e.val.map (residue n)).IsDiag := by
  have heSupport := coordinateSites_subset he
  have h₁ : e.val.out.1 ∈ supportSites I := heSupport (by simp [coordinateSites])
  have h₂ : e.val.out.2 ∈ supportSites I := heSupport (by simp [coordinateSites])
  rw [map_out_eq, Sym2.mk_isDiag_iff]
  intro h
  apply e.property
  have heq : (Sym2.mk e.val.out.1 e.val.out.2).IsDiag :=
    Sym2.mk_isDiag_iff.mpr (hRes h₁ h₂ h)
  simpa only [mk_out_eq] using heq

private def liftedIndex {d n : ℕ} (I : Finset (DisorderIndex d))
    (hRes : Set.InjOn (residue n) (supportSites I : Set (Lattice d))) (i : I) :
    Bond (Torus d n) ⊕ Torus d n :=
  match i with
  | ⟨Sum.inl e, he⟩ => Sum.inl ⟨e.val.map (residue n), liftedBond_not_diag hRes he⟩
  | ⟨Sum.inr x, _⟩ => Sum.inr (residue n x)

private theorem liftedIndex_injective {d n : ℕ} (I : Finset (DisorderIndex d))
    (hRes : Set.InjOn (residue n) (supportSites I : Set (Lattice d))) :
    Function.Injective (liftedIndex I hRes) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  apply Subtype.ext
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hmap : i.val.map (residue n) = j.val.map (residue n) := by
        exact congrArg Subtype.val (Sum.inl.inj h)
      rw [map_out_eq, map_out_eq] at hmap
      have hi₁ : i.val.out.1 ∈ supportSites I := coordinateSites_subset hi (by simp [coordinateSites])
      have hi₂ : i.val.out.2 ∈ supportSites I := coordinateSites_subset hi (by simp [coordinateSites])
      have hj₁ : j.val.out.1 ∈ supportSites I := coordinateSites_subset hj (by simp [coordinateSites])
      have hj₂ : j.val.out.2 ∈ supportSites I := coordinateSites_subset hj (by simp [coordinateSites])
      apply congrArg Sum.inl
      apply Subtype.ext
      have hpair : Sym2.mk i.val.out.1 i.val.out.2 = Sym2.mk j.val.out.1 j.val.out.2 := by
        apply Sym2.eq_iff.mpr
        rcases Sym2.eq_iff.mp hmap with hpair | hpair
        · exact Or.inl ⟨hRes hi₁ hj₁ hpair.1, hRes hi₂ hj₂ hpair.2⟩
        · exact Or.inr ⟨hRes hi₁ hj₂ hpair.1, hRes hi₂ hj₁ hpair.2⟩
      simpa only [mk_out_eq] using hpair
    | inr j => simp [liftedIndex] at h
  | inr i =>
    cases j with
    | inl j => simp [liftedIndex] at h
    | inr j =>
      have hi' : i ∈ supportSites I := coordinateSites_subset hi (by simp [coordinateSites])
      have hj' : j ∈ supportSites I := coordinateSites_subset hj (by simp [coordinateSites])
      exact congrArg Sum.inr (hRes hi' hj' (Sum.inr.inj h))

private theorem repeatDisorder_liftedIndex {d n : ℕ} (I : Finset (DisorderIndex d))
    (hRes : Set.InjOn (residue n) (supportSites I : Set (Lattice d)))
    (ω : Disorder (Torus d n)) (i : I) :
    repeatDisorder ω i.val = ω (liftedIndex I hRes i) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | inl e =>
    simp only [repeatDisorder, liftedIndex, bondValue,
      liftedBond_not_diag hRes hi, not_false_eq_true, dite_true]
  | inr x => rfl

private def periodizedVariance {d n : ℕ} (B : Torus d n → ℝ) (t γ : ℝ) :
    DisorderIndex d → ℝ≥0 := fun i => Real.toNNReal <| match i with
  | Sum.inl e => t * B (residue n (e.val.out.2 - e.val.out.1))
  | Sum.inr _ => γ

private theorem liftedIndex_variance {d n : ℕ} {B : Torus d n → ℝ}
    (hEven : ∀ z, B (-z) = B z) (t γ : ℝ) (I : Finset (DisorderIndex d))
    (hRes : Set.InjOn (residue n) (supportSites I : Set (Lattice d))) (i : I) :
    disorderVariance B t γ (liftedIndex I hRes i) = periodizedVariance B t γ i.val := by
  rcases i with ⟨i, hi⟩
  cases i with
  | inl e =>
    let b := e.val.map (residue n)
    change (t * B (b.out.2 - b.out.1)).toNNReal =
      (t * B (residue n (e.val.out.2 - e.val.out.1))).toNNReal
    have hSub : residue n (e.val.out.2 - e.val.out.1) =
        residue n e.val.out.2 - residue n e.val.out.1 := by
      funext j
      simp [residue]
    have hRep : Sym2.mk b.out.1 b.out.2 = Sym2.mk (residue n e.val.out.1) (residue n e.val.out.2) :=
      (Quot.out_eq b).trans (map_out_eq (residue n) e.val)
    rcases Sym2.eq_iff.mp hRep with h | h
    · rw [h.1, h.2, hSub]
    · rw [h.1, h.2, hSub, ← neg_sub (residue n e.val.out.2) (residue n e.val.out.1), hEven]
  | inr x => rfl

private theorem tendsto_periodizedVariance {d : ℕ} {K : Lattice d → ℝ} {Ks : ∀ n, Torus d n → ℝ}
    (hKs : IsAdmissible K Ks) (t γ : ℝ) (i : DisorderIndex d) :
    Tendsto (fun n => periodizedVariance (Ks n) t γ i) atTop (𝓝 (disorderVariance K t γ i)) := by
  cases i with
  | inl e =>
    exact (continuous_real_toNNReal.tendsto _).comp ((hKs.2.1 (e.val.out.2 - e.val.out.1)).const_mul t)
  | inr x => exact tendsto_const_nhds

def gaussianProduct {I : Type} (v : I → ℝ≥0) : ProbabilityMeasure (I → ℝ) :=
  ⟨Measure.infinitePi (fun i => gaussianReal 0 (v i)), inferInstance⟩

theorem gaussianProduct_map_standardScale {I : Type} (v : I → ℝ≥0) :
    (gaussianProduct (fun _ : I => 1) : Measure (I → ℝ)).map
      (fun g i => Real.sqrt (v i) * g i) = (gaussianProduct v : Measure (I → ℝ)) := by
  change (Measure.infinitePi (fun _ : I => gaussianReal 0 1)).map
    (fun g i => Real.sqrt (v i) * g i) = Measure.infinitePi (fun i => gaussianReal 0 (v i))
  rw [Measure.infinitePi_map_pi _ (fun i => by fun_prop)]
  congr 1
  funext i
  have hEq : NNReal.mk (Real.sqrt (v i) ^ 2) (sq_nonneg _) = v i :=
    NNReal.eq (Real.sq_sqrt (v i).coe_nonneg)
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, hEq]

private theorem gaussianProduct_tendsto {I : Type} [Finite I] {v : ℕ → I → ℝ≥0} {w : I → ℝ≥0}
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i))) :
    Tendsto (fun n => gaussianProduct (v n)) atTop (𝓝 (gaussianProduct w)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let base := (gaussianProduct (fun _ : I => 1) : Measure (I → ℝ))
  have : IsProbabilityMeasure base := inferInstanceAs (IsProbabilityMeasure
    (gaussianProduct (fun _ : I => 1) : Measure (I → ℝ)))
  let scale (s : I → ℝ≥0) (g : I → ℝ) : I → ℝ := fun i => Real.sqrt (s i) * g i
  have hScaleMeas (s : I → ℝ≥0) : Measurable (scale s) := measurable_pi_iff.mpr fun i => by
    change Measurable (fun g : I → ℝ => Real.sqrt (s i) * g i)
    fun_prop
  have hScaleMap (s : I → ℝ≥0) : base.map (scale s) = (gaussianProduct s : Measure (I → ℝ)) :=
    gaussianProduct_map_standardScale s
  have hRep (s : I → ℝ≥0) : (∫ g, f g ∂(gaussianProduct s : Measure (I → ℝ))) =
      ∫ g, f (scale s g) ∂base := by
    rw [← hScaleMap s, integral_map_of_stronglyMeasurable (hScaleMeas s) f.continuous.measurable.stronglyMeasurable]
  simp_rw [hRep]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun n => (f.continuous.measurable.comp (hScaleMeas _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun g => f.norm_coe_le_norm _
  · refine Eventually.of_forall fun g => f.continuous.continuousAt.tendsto.comp ?_
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((Real.continuous_sqrt.tendsto _).comp
      ((NNReal.continuous_coe.tendsto _).comp (hv i))).mul_const _

private theorem torusLaw_restrict_disorder {d n : ℕ} {B : Torus d n → ℝ}
    (hEven : ∀ z, B (-z) = B z) (t γ : ℝ) (I : Finset (DisorderIndex d))
    (hRes : Set.InjOn (residue n) (supportSites I : Set (Lattice d))) :
    (torusJointLaw B t γ).map (fun x => I.restrict x.1) =
      (gaussianProduct (fun i : I => periodizedVariance B t γ i.val) : Measure (I → ℝ)) := by
  have hProj : Measurable (fun x : DisorderState d => I.restrict x.1) :=
    I.measurable_restrict.comp measurable_fst
  rw [torusJointLaw, Measure.map_map hProj torusJointLaw_map_measurable]
  change (disorderLaw B t γ).map (fun ω (i : I) => repeatDisorder ω i.val) = _
  simp_rw [repeatDisorder_liftedIndex I hRes]
  change (Measure.infinitePi (fun i => gaussianReal 0 (disorderVariance B t γ i))).map
    (fun ω i => ω (liftedIndex I hRes i)) =
      Measure.infinitePi (fun i : I => gaussianReal 0 (periodizedVariance B t γ i.val))
  rw [Measure.map_infinitePi_infinitePi_of_inj (liftedIndex_injective I hRes)]
  simp_rw [liftedIndex_variance hEven t γ I hRes]

theorem periodicLimit_disorder_marginal {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    {L : JointLaw d} (hL : IsPeriodicLimit K t γ L) :
    (L : Measure (DisorderState d)).map Prod.fst = disorderLaw K t γ := by
  obtain ⟨Ks, hKs, j, hj, hconv⟩ := hL
  let laws : ℕ → JointLaw d := fun m => ⟨torusJointLaw (Ks (j m)) t γ, inferInstance⟩
  have hweak : Tendsto laws atTop (𝓝 L) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hconv
  let μ : Measure (Disorder (Lattice d)) := (L : Measure (DisorderState d)).map Prod.fst
  let products (I : Finset (DisorderIndex d)) : Measure (I → ℝ) :=
    (gaussianProduct (fun i : I => disorderVariance K t γ i.val) : Measure (I → ℝ))
  have hTarget : IsProjectiveLimit (disorderLaw K t γ) products := by
    intro I
    change (Measure.infinitePi (fun i => gaussianReal 0 (disorderVariance K t γ i))).map I.restrict =
      Measure.infinitePi (fun i : I => gaussianReal 0 (disorderVariance K t γ i.val))
    rw [Measure.infinitePi_map_restrict, Measure.infinitePi_eq_pi]
  have hActual : IsProjectiveLimit μ products := by
    intro I
    let proj : DisorderState d → (I → ℝ) := fun x => I.restrict x.1
    have hProj : Continuous proj := I.continuous_restrict.comp continuous_fst
    have hMap : Tendsto (fun m => (laws m).map proj) atTop (𝓝 (L.map proj)) :=
      ((ProbabilityMeasure.continuous_map hProj).tendsto L).comp hweak
    have hProduct := (gaussianProduct_tendsto fun i : I =>
      tendsto_periodizedVariance hKs t γ i.val).comp hj.tendsto_atTop
    have hTail : (fun m => (laws m).map proj) =ᶠ[atTop]
        (fun m => gaussianProduct (fun i : I => periodizedVariance (Ks (j m)) t γ i.val)) := by
      filter_upwards [hj.tendsto_atTop.eventually hKs.1,
        hj.tendsto_atTop.eventually (eventually_residue_injective (supportSites I))]
          with m hm hs
      apply Subtype.ext
      exact torusLaw_restrict_disorder hm.2.2.1 t γ I hs
    have hIdent := congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique hMap (hProduct.congr' hTail.symm))
    rw [ProbabilityMeasure.toMeasure_map] at hIdent
    change (((L : Measure (DisorderState d)).map Prod.fst).map I.restrict) = products I
    rw [Measure.map_map I.measurable_restrict measurable_fst]
    exact hIdent
  exact hActual.unique hTarget

end

end SpinGlass
