-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffResidual
public import Parisi.Vendor.Volume.SpinGlassOrder.GibbsPerturbation
public import Parisi.Vendor.Volume.SpinGlassOrder.TorusSpecification

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal ProbabilityTheory Topology

noncomputable section

def torusDeletedBondMass {d n : ℕ} (Λ : Finset (Torus d n)) (R : ℕ)
    (ω : Disorder (Torus d n)) : ℝ :=
  ∑ e : Bond (Torus d n),
    if (∃ x ∈ Λ, x ∈ e.val) ∧ R < bondRadius residueSize e then |ω (.inl e)| else 0

theorem abs_torusLocalExponent_sub_cutoff_le {d n : ℕ} (Λ : Finset (Torus d n))
    (R : ℕ) (ω : Disorder (Torus d n)) (σ : Config (Torus d n)) :
    |localExponent Λ ω σ - localExponent Λ (cutoffDisorder residueSize R ω) σ| ≤
      torusDeletedBondMass Λ R ω := by
  simp only [localExponent, cutoffDisorder, fieldValue, tsum_fintype, torusDeletedBondMass]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e _
  by_cases hMeet : ∃ x ∈ Λ, x ∈ e.val
  · by_cases hShort : bondRadius residueSize e ≤ R
    · simp [hMeet, hShort, not_lt_of_ge hShort]
    · have hLong := lt_of_not_ge hShort
      simp [hMeet, hShort, hLong, abs_mul]
  · simp [hMeet]

private theorem abs_gibbsUpdate_perturbation_le {V : Type}
    [MeasurableSingletonClass (Config V)] (Λ : Finset V) (ω ν : Disorder V)
    (ζ : Config V) (f : Config V → ℝ) {C D : ℝ}
    (hf : ∀ σ, |f σ| ≤ C) (hDiff : ∀ σ, |localExponent Λ ω σ - localExponent Λ ν σ| ≤ D) :
    |(∫ σ, f σ ∂(gibbsUpdate Λ ω ζ : Measure (Config V))) -
      ∫ σ, f σ ∂(gibbsUpdate Λ ν ζ : Measure (Config V))| ≤ 2 * C * D := by
  let base (s : Config Λ) := localExponent Λ ν (resample Λ s ζ)
  let perturb (s : Config Λ) := localExponent Λ ω (resample Λ s ζ) - base s
  let test (s : Config Λ) := f (resample Λ s ζ)
  have hScores : (fun s => base s + perturb s) = fun s => localExponent Λ ω (resample Λ s ζ) := by
    funext s
    dsimp [base, perturb]
    ring
  have h := abs_finiteEnergyMean_perturbation_le base perturb test (fun s => hf _) (fun s => hDiff _)
  rw [hScores] at h
  simpa only [gibbsUpdate_integral, finiteEnergyMean, base, test] using h

private theorem integral_finiteGibbsState_localUpdate {V : Type} [Fintype V]
    [MeasurableSingletonClass (Config V)] (Λ : Finset V) (ω : Disorder V) (f : Config V → ℝ) :
    (∫ ζ, (∫ σ, f σ ∂(gibbsUpdate Λ ω ζ : Measure (Config V)))
        ∂(finiteGibbsState ω : Measure (Config V))) =
      ∫ σ, f σ ∂(finiteGibbsState ω : Measure (Config V)) := by
  let μ : Measure (Config V) := finiteGibbsState ω
  let κ : Kernel (Config V) (Config V) :=
    ⟨fun ζ => (gibbsUpdate Λ ω ζ : Measure (Config V)), Measurable.of_discrete⟩
  have : IsMarkovKernel κ := by
    constructor
    intro ζ
    change IsProbabilityMeasure (gibbsUpdate Λ ω ζ : Measure (Config V))
    infer_instance
  have hFixed : κ ∘ₘ μ = μ := finiteGibbsState_bind ω Λ
  have hComp : (κ ∘ₖ Kernel.const Unit μ) () = μ :=
    Measure.comp_eq_comp_const_apply.symm.trans hFixed
  have hi : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [hComp]
    exact Integrable.of_finite
  have hInt := Kernel.integral_comp hi
  change (∫ ζ, (∫ σ, f σ ∂κ ζ) ∂μ) = ∫ σ, f σ ∂μ
  simpa only [hComp, Kernel.const_apply] using hInt.symm

theorem cutoffResidual_repeat_le_deletedBondMass {d n R : ℕ} (Λ W : Finset (Lattice d))
    (hn : 2 * R < n + 2)
    (hInj : Set.InjOn (residue (d := d) n) ↑(latticeCutoffSites Λ R ∪ W))
    (ω : Disorder (Torus d n)) (f : Config (Lattice d) → ℝ)
    (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ) {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    cutoffResidual Λ R f (repeatDisorder ω, repeatedGibbs ω) ≤
      2 * C * torusDeletedBondMass (Λ.image (residue n)) R ω := by
  let region := Λ.image (residue n)
  let μ : Measure (Config (Torus d n)) := finiteGibbsState ω
  let full (ζ : Config (Torus d n)) :=
    ∫ σ, f (repeatConfig σ) ∂(gibbsUpdate region ω ζ : Measure (Config (Torus d n)))
  let cut (ζ : Config (Torus d n)) :=
    ∫ σ, f (repeatConfig σ) ∂(gibbsUpdate region (cutoffDisorder residueSize R ω) ζ :
      Measure (Config (Torus d n)))
  have hFull : (∫ σ, f σ ∂(repeatedGibbs ω : Measure (Config (Lattice d)))) = ∫ ζ, full ζ ∂μ :=
    (integral_repeatedGibbs ω f).trans
      ((integral_finiteGibbsState ω (fun σ => f (repeatConfig σ))).symm.trans
        (integral_finiteGibbsState_localUpdate region ω (fun σ => f (repeatConfig σ))).symm)
  have hCut : (∫ ζ, cutoffExpectation Λ R f (repeatDisorder ω) ζ
        ∂(repeatedGibbs ω : Measure (Config (Lattice d)))) = ∫ ζ, cut ζ ∂μ := by
    have hm := cutoffExpectation_measurable_exterior Λ W R f hf (repeatDisorder ω)
    rw [repeatedGibbs_eq_map_finiteGibbsState,
      integral_map repeatConfig_measurable.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ζ =>
      integral_gibbsUpdate_latticeCutoff_repeat_eq_torus Λ W hn hInj ω ζ f hf)
  have hPoint (ζ : Config (Torus d n)) :
      |full ζ - cut ζ| ≤ 2 * C * torusDeletedBondMass region R ω :=
    abs_gibbsUpdate_perturbation_le region ω (cutoffDisorder residueSize R ω) ζ
      (fun σ => f (repeatConfig σ)) (fun σ => hC (repeatConfig σ))
      (abs_torusLocalExponent_sub_cutoff_le region R ω)
  change |(∫ σ, f σ ∂(repeatedGibbs ω : Measure (Config (Lattice d)))) -
      ∫ ζ, cutoffExpectation Λ R f (repeatDisorder ω) ζ
        ∂(repeatedGibbs ω : Measure (Config (Lattice d)))| ≤ _
  rw [hFull, hCut, ← integral_sub Integrable.of_finite Integrable.of_finite]
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall (fun ζ => (Real.norm_eq_abs _).trans_le (hPoint ζ))))

private def unorderedWeight {V : Type} (w : Bond V → ℝ≥0∞) (e : Sym2 V) : ℝ≥0∞ :=
  if h : ¬e.IsDiag then w ⟨e, h⟩ else 0

private theorem sum_incident_eq {V : Type} [Fintype V] [DecidableEq V] [Fintype (Bond V)] (w : Bond V → ℝ≥0∞) (x : V) :
    (∑ e : Bond V, if x ∈ e.val then w e else 0) =
      ∑ y : V, unorderedWeight w (Sym2.mk x y) := by
  let incident : Finset (Bond V) := Finset.univ.filter (fun e => x ∈ e.val)
  let meet (e : Bond V) (he : e ∈ incident) : x ∈ e.val :=
    (Finset.mem_filter.mp he).2
  let other (e : Bond V) (he : e ∈ incident) := Sym2.Mem.other (meet e he)
  calc
    _ = ∑ e ∈ incident, w e := (Finset.sum_filter ..).symm
    _ = ∑ y ∈ Finset.univ.erase x, unorderedWeight w (Sym2.mk x y) := by
      refine Finset.sum_bij other ?_ ?_ ?_ ?_
      · intro e he
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro h
        apply e.2
        rw [← Sym2.other_spec (meet e he), Sym2.mk_isDiag_iff]
        exact h.symm
      · intro e he b hb h
        exact Subtype.ext ((Sym2.other_spec (meet e he)).symm.trans
          ((congrArg (Sym2.mk x) h).trans (Sym2.other_spec (meet b hb))))
      · intro y hy
        let e : Bond V := ⟨Sym2.mk x y, Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp hy).1.symm⟩
        have he : e ∈ incident := Finset.mem_filter.mpr
          ⟨Finset.mem_univ e, Sym2.mem_iff.mpr (Or.inl rfl)⟩
        exact ⟨e, he, Sym2.congr_right.mp (Sym2.other_spec (meet e he))⟩
      · intro e he
        rw [Sym2.other_spec (meet e he), unorderedWeight, dite_eq_left e.2]
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      simp [unorderedWeight, Sym2.mk_isDiag_iff]

private theorem sum_bonds_le_rows {V : Type} [Fintype V] [DecidableEq V] [Fintype (Bond V)] (Λ : Finset V) (w : Bond V → ℝ≥0∞) :
    (∑ e : Bond V, if ∃ x ∈ Λ, x ∈ e.val then w e else 0) ≤
      ∑ x ∈ Λ, ∑ y : V, unorderedWeight w (Sym2.mk x y) := by
  calc
    _ ≤ ∑ e : Bond V, ∑ x ∈ Λ, if x ∈ e.val then w e else 0 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : ∃ x ∈ Λ, x ∈ e.val
      · obtain ⟨x, hx, hxe⟩ := h
        simp only [ite_eq_left (show ∃ y ∈ Λ, y ∈ e.val from ⟨x, hx, hxe⟩)]
        simpa only [ite_eq_left hxe] using
          (Finset.single_le_sum (f := fun y => if y ∈ e.val then w e else 0)
            (fun _ _ => zero_le) hx)
      · simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [sum_incident_eq]

theorem lintegral_torusDeletedBondMass_le {d n : ℕ} {K : Torus d n → ℝ} (hK : IsKernel K)
    {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) (Λ : Finset (Torus d n)) (R : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (torusDeletedBondMass Λ R ω) ∂disorderLaw K t γ) ≤
      (Λ.card : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt t) * standardAbsMean) * torusSqrtTail K R := by
  let α : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt t) * standardAbsMean
  let weight (e : Bond (Torus d n)) : ℝ≥0∞ :=
    if R < bondRadius residueSize e then
      ∫⁻ ω, ENNReal.ofReal |ω (.inl e)| ∂disorderLaw K t γ
    else 0
  let term (e : Bond (Torus d n)) (ω : Disorder (Torus d n)) : ℝ :=
    if (∃ x ∈ Λ, x ∈ e.val) ∧ R < bondRadius residueSize e then |ω (.inl e)| else 0
  have hTermNonneg (e : Bond (Torus d n)) (ω : Disorder (Torus d n)) : 0 ≤ term e ω := by
    unfold term
    split <;> positivity
  have hIntegral (e : Bond (Torus d n)) :
      (∫⁻ ω, ENNReal.ofReal (term e ω) ∂disorderLaw K t γ) =
        if ∃ x ∈ Λ, x ∈ e.val then weight e else 0 := by
    by_cases hm : ∃ x ∈ Λ, x ∈ e.val <;>
      by_cases hr : R < bondRadius residueSize e <;> simp [term, weight, hm, hr]
  have hRow (x y : Torus d n) :
      unorderedWeight weight (Sym2.mk x y) =
        α * (if R < residueSize (y - x) then ENNReal.ofReal (Real.sqrt (K (y - x))) else 0) := by
    by_cases hxy : x = y
    · subst y
      simp [unorderedWeight, Sym2.mk_isDiag_iff, residueSize]
    · have hDiag : ¬(Sym2.mk x y).IsDiag := Sym2.mk_isDiag_iff.not.mpr hxy
      let e : Bond (Torus d n) := ⟨Sym2.mk x y, hDiag⟩
      have hRadius : bondRadius residueSize e = residueSize (y - x) :=
        bondRadius_eq residueSize residueSize_neg rfl
      have hb (ω : Disorder (Torus d n)) : ω (.inl e) = bondValue ω (Sym2.mk x y) := by
        simp only [bondValue, dite_eq_left hDiag, e]
      rw [unorderedWeight, dite_eq_left hDiag]
      change weight e = _
      simp only [weight, hRadius, hb, lintegral_abs_bondValue hK ht γ x y]
      by_cases hr : R < residueSize (y - x)
      · simp only [hr, ite_true, α, Real.sqrt_mul ht,
          ENNReal.ofReal_mul (Real.sqrt_nonneg t)]
        ac_rfl
      · simp [hr]
  have hRows (x : Torus d n) :
      (∑ y : Torus d n, unorderedWeight weight (Sym2.mk x y)) = α * torusSqrtTail K R := by
    simp only [hRow, ← Finset.mul_sum]
    congr 1
    unfold torusSqrtTail
    refine Finset.sum_bij (fun y _ => y - x) (fun _ _ => Finset.mem_univ _)
      (fun y _ z _ hyz => by
        simpa only [sub_add_cancel] using congrArg (fun u : Torus d n => u + x) hyz) ?_ ?_
    · intro z _
      exact ⟨z + x, Finset.mem_univ _, by abel⟩
    · intro y _
      by_cases h : R < residueSize (y - x) <;> simp [h]
  calc
    _ = ∑ e : Bond (Torus d n), if ∃ x ∈ Λ, x ∈ e.val then weight e else 0 := by
      change (∫⁻ ω, ENNReal.ofReal (∑ e, term e ω) ∂disorderLaw K t γ) = _
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => hTermNonneg e _)]
      rw [lintegral_finsetSum _ (fun e _ => by
        by_cases h : (∃ x ∈ Λ, x ∈ e.val) ∧ R < bondRadius residueSize e
        · simp only [term, h, and_self, ite_true]
          fun_prop
        · simp only [term, h, ite_false]
          exact measurable_const)]
      simp only [hIntegral]
    _ ≤ ∑ x ∈ Λ, ∑ y : Torus d n, unorderedWeight weight (Sym2.mk x y) := sum_bonds_le_rows Λ weight
    _ = _ := by
      simp only [hRows, Finset.sum_const, nsmul_eq_mul, mul_assoc, α]

def cutoffTailFactor (size : ℕ) (t C : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * C) * (size : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt t) * standardAbsMean)

theorem cutoffTailFactor_ne_top (size : ℕ) (t C : ℝ) : cutoffTailFactor size t C ≠ ∞ := by
  unfold cutoffTailFactor
  have hMean := standardAbsMean_lt_top.ne
  finiteness

theorem ofReal_integral_cutoffResidual_torus_le {d n R : ℕ} (Λ W : Finset (Lattice d))
    (hn : 2 * R < n + 2)
    (hInj : Set.InjOn (residue (d := d) n) ↑(latticeCutoffSites Λ R ∪ W))
    {K : Torus d n → ℝ} (hK : IsKernel K) {t : ℝ} (ht : 0 ≤ t) (γ : ℝ)
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    ENNReal.ofReal (∫ p, cutoffResidual Λ R f p ∂torusJointLaw K t γ) ≤
      cutoffTailFactor Λ.card t C * torusSqrtTail K R := by
  have hInt : Integrable (cutoffResidual Λ R f) (torusJointLaw K t γ) :=
    (cutoffResidualTest Λ W R f hf hC).integrable _
  have hM : Measurable (fun p => ENNReal.ofReal (cutoffResidual Λ R f p)) :=
    (continuous_cutoffResidual Λ W R f hf).measurable.ennreal_ofReal
  have hC₀ : 0 ≤ 2 * C := mul_nonneg (by norm_num) ((abs_nonneg _).trans (hC (fun _ => false)))
  let Δ := Λ.image (residue n)
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => abs_nonneg _),
    torusJointLaw, lintegral_map hM torusJointLaw_map_measurable]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * C * torusDeletedBondMass Δ R ω) ∂disorderLaw K t γ := by
      apply lintegral_mono
      intro ω
      exact ENNReal.ofReal_le_ofReal (cutoffResidual_repeat_le_deletedBondMass Λ W hn hInj ω f hf hC)
    _ = ENNReal.ofReal (2 * C) *
        ∫⁻ ω, ENNReal.ofReal (torusDeletedBondMass Δ R ω) ∂disorderLaw K t γ := by
      simp_rw [ENNReal.ofReal_mul hC₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      refine (mul_le_mul' (le_refl (ENNReal.ofReal (2 * C)))
        (lintegral_torusDeletedBondMass_le hK ht γ Δ R)).trans ?_
      have hCard : (Δ.card : ℝ≥0∞) ≤ (Λ.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_image_le
      simp only [cutoffTailFactor, mul_assoc]
      gcongr

end

end SpinGlass
