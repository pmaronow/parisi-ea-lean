-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.SpinGlassOrder.PositiveVarianceConcavity

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical Topology

noncomputable section

def positiveVarianceDomain (I : Type) : Set (I → ℝ) := {v | ∀ i, 0 < v i}

theorem monomialPressure_reindex {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (sites : I → Finset S) (v : I → ℝ) (e : I ≃ J) :
    monomialPressure (sites ∘ e.symm) (v ∘ e.symm) = monomialPressure sites v := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  let T := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e
  have hT : MeasurePreserving T (standardGaussianVector I) (standardGaussianVector J) :=
    measurePreserving_piCongrLeft (fun _ : J => standardNormal) e
  have hExponent (g : I → ℝ) (σ : Config S) :
      monomialExponent (sites ∘ e.symm) (v ∘ e.symm) (T g) σ =
        monomialExponent sites v g σ := by
    have hEval (j : J) : T g j = g (e.symm j) := by
      simpa only [e.apply_symm_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e g (e.symm j))
    unfold monomialExponent
    simpa only [Function.comp_apply, hEval, spinMonomial] using
      e.symm.sum_comp (fun i => Real.sqrt (v i) * g i * spinMonomial sites i σ)
  unfold monomialPressure
  rw [← hT.integral_comp' (fun g => Real.log (monomialPartition (sites ∘ e.symm) (v ∘ e.symm) g))]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    simp only [monomialPartition, hExponent]

private theorem convex_varianceDomain (I : Type) : Convex ℝ (varianceDomain I) := by
  intro v hv w hw a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))

theorem monomialPressure_concaveOn_of_positive {S I : Type} [Fintype S] [Fintype I]
    (sites : I → Finset S)
    (hOpen : ConcaveOn ℝ (positiveVarianceDomain I) (monomialPressure sites)) :
    ConcaveOn ℝ (varianceDomain I) (monomialPressure sites) := by
  refine ⟨convex_varianceDomain I, ?_⟩
  intro v hv w hw a b ha hb hab
  let z := a • v + b • w
  let shift (u : I → ℝ) (ε : ℝ) := affineVariances u (fun _ => 1) ε
  have hz : z ∈ varianceDomain I := convex_varianceDomain I hv hw ha hb hab
  have hShiftPos {u : I → ℝ} (hu : u ∈ varianceDomain I) {ε : ℝ} (hε : 0 < ε) :
      shift u ε ∈ positiveVarianceDomain I := by
    intro i
    simpa only [shift, affineVariances, mul_one] using add_pos_of_nonneg_of_pos (hu i) hε
  have hShiftMix (ε : ℝ) : a • shift v ε + b • shift w ε = shift z ε := by
    funext i
    change a * (v i + ε * 1) + b * (w i + ε * 1) = (a * v i + b * w i) + ε * 1
    linear_combination ε * hab
  have hlim {u : I → ℝ} (hu : u ∈ varianceDomain I) :
      Tendsto (fun ε => monomialPressure sites (shift u ε)) (𝓝[>] 0) (𝓝 (monomialPressure sites u)) := by
    have h := monomialPressure_hasDerivWithinAt_affine sites u (fun _ => 1)
      (s := Ici 0) (x := 0) (le_refl 0) (fun ε hε i => by
        simpa only [affineVariances, mul_one] using add_nonneg (hu i) hε)
    have h0 : shift u 0 = u := by funext i; simp [shift, affineVariances]
    simpa only [shift, h0] using
      h.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      a • monomialPressure sites (shift v ε) + b • monomialPressure sites (shift w ε) ≤
        monomialPressure sites (shift z ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [hShiftMix] using hOpen.2 (hShiftPos hv hε) (hShiftPos hw hε) ha hb hab
  exact le_of_tendsto_of_tendsto ((hlim hv).const_mul a |>.add ((hlim hw).const_mul b)) (hlim hz) hle

theorem monomialVarianceConcavity_of_fin
    (hFin : ∀ (S : Type) [Fintype S] (n : ℕ) (sites : Fin n → Finset S),
      ConcaveOn ℝ (positiveVarianceDomain (Fin n)) (monomialPressure sites)) :
    MonomialVarianceConcavity := by
  intro S I _ _ sites
  let e := Fintype.equivFin I
  refine monomialPressure_concaveOn_of_positive sites ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab i
    change 0 < a * x i + b * y i
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : b = 1 := by simpa using hab
      simp [hb', hy i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
  · intro x hx y hy a b ha hb hab
    have hx' : x ∘ e.symm ∈ positiveVarianceDomain (Fin (Fintype.card I)) := fun i => hx (e.symm i)
    have hy' : y ∘ e.symm ∈ positiveVarianceDomain (Fin (Fintype.card I)) := fun i => hy (e.symm i)
    have h := (hFin S (Fintype.card I) (sites ∘ e.symm)).2 hx' hy' ha hb hab
    change _ ≤ monomialPressure (sites ∘ e.symm) ((a • x + b • y) ∘ e.symm) at h
    simpa only [monomialPressure_reindex] using h

theorem monomialVarianceConcavity : MonomialVarianceConcavity :=
  monomialVarianceConcavity_of_fin fun _S _ _n sites => monomialPressure_concaveOn_positive_fin sites

theorem physicalHeat : PhysicalHeat :=
  physicalHeat_of_monomialVarianceConcavity monomialVarianceConcavity

end

end SpinGlass
