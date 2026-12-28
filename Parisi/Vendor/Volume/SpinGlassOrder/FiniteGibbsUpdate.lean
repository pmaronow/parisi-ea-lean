-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Specification
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

namespace SpinGlass

open MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section

variable {V : Type} [Fintype V]

theorem localExponent_univ_eq_finiteExponent (ω : Disorder V) (σ : Config V) :
    localExponent Finset.univ ω σ = finiteExponent ω σ := by
  unfold localExponent finiteExponent
  rw [tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact ite_eq_left ⟨e.val.out.1, Finset.mem_univ _, Sym2.out_fst_mem _⟩

private def univConfigEquiv : Config (Finset.univ : Finset V) ≃ Config V where
  toFun s x := s ⟨x, Finset.mem_univ x⟩
  invFun σ x := σ x
  left_inv s := by
    funext x
    rfl
  right_inv σ := rfl

theorem integral_gibbsUpdate_univ [MeasurableSingletonClass (Config V)]
    (ω : Disorder V) (ζ : Config V) (f : Config V → ℝ) :
    (∫ σ, f σ ∂(gibbsUpdate Finset.univ ω ζ : Measure (Config V))) = finiteGibbsMean ω f := by
  have hResample (s : Config (Finset.univ : Finset V)) :
      resample Finset.univ s ζ = univConfigEquiv s := by
    funext x
    simp only [resample, Finset.mem_univ, dite_true, univConfigEquiv, Equiv.coe_fn_mk]
  rw [gibbsUpdate_integral]
  simp only [hResample, localExponent_univ_eq_finiteExponent, finiteGibbsMean, finitePartition]
  have hsum (g : Config V → ℝ) : (∑ s, g (univConfigEquiv s)) = ∑ σ, g σ :=
    univConfigEquiv.sum_comp g
  rw [hsum (fun σ => Real.exp (finiteExponent ω σ) * f σ),
    hsum (fun σ => Real.exp (finiteExponent ω σ))]

theorem hasSummableRows_finite (ω : Disorder V) : HasSummableRows ω :=
  fun _ => (hasSum_fintype _).summable

private theorem gibbsUpdate_measure_measurable_finite [MeasurableSingletonClass (Config V)]
    (Λ : Finset V) (ω : Disorder V) :
    Measurable (fun σ : Config V => (gibbsUpdate Λ ω σ : Measure (Config V))) :=
  Measurable.of_discrete

theorem gibbsUpdate_consistent_finite [MeasurableSingletonClass (Config V)]
    (ω : Disorder V) {Λ Λ' : Finset V} (hsub : Λ ⊆ Λ') (ζ : Config V) :
    (gibbsUpdate Λ' ω ζ : Measure (Config V)).bind
        (fun σ => (gibbsUpdate Λ ω σ : Measure (Config V))) =
      (gibbsUpdate Λ' ω ζ : Measure (Config V)) :=
  gibbsUpdate_bind_of_measurable hsub (hasSummableRows_finite ω)
    (gibbsUpdate_measure_measurable_finite Λ ω) ζ

def finiteGibbsState (ω : Disorder V) : State V :=
  gibbsUpdate Finset.univ ω (fun _ => false)

theorem integral_finiteGibbsState [MeasurableSingletonClass (Config V)]
    (ω : Disorder V) (f : Config V → ℝ) :
    (∫ σ, f σ ∂(finiteGibbsState ω : Measure (Config V))) = finiteGibbsMean ω f :=
  integral_gibbsUpdate_univ ω (fun _ => false) f

theorem gibbsUpdate_univ_eq_finiteGibbsState [MeasurableSingletonClass (Config V)]
    (ω : Disorder V) (ζ : Config V) :
    gibbsUpdate Finset.univ ω ζ = finiteGibbsState ω := by
  apply Subtype.ext
  ext1 A hA
  let μ : Measure (Config V) := gibbsUpdate Finset.univ ω ζ
  let ν : Measure (Config V) := finiteGibbsState ω
  let f := A.indicator (fun _ => (1 : ℝ))
  have hEq := (integral_gibbsUpdate_univ ω ζ f).trans (integral_finiteGibbsState ω f).symm
  have hIndicator (m : Measure (Config V)) : (∫ σ, f σ ∂m) = (m A).toReal :=
    integral_indicator_one hA
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (gibbsUpdate Finset.univ ω ζ : Measure (Config V)) A)
    (measure_ne_top (finiteGibbsState ω : Measure (Config V)) A)).mp
      ((hIndicator μ).symm.trans (hEq.trans (hIndicator ν)))

theorem finiteGibbsState_bind [MeasurableSingletonClass (Config V)]
    (ω : Disorder V) (Λ : Finset V) :
    (finiteGibbsState ω : Measure (Config V)).bind
        (fun σ => (gibbsUpdate Λ ω σ : Measure (Config V))) =
      (finiteGibbsState ω : Measure (Config V)) :=
  gibbsUpdate_consistent_finite ω (Finset.subset_univ Λ) (fun _ => false)

theorem isGibbs_finiteGibbsState [MeasurableSingletonClass (Config V)]
    (ω : Disorder V) : IsGibbs ω (finiteGibbsState ω) := by
  refine ⟨hasSummableRows_finite ω, fun Λ A hA => ?_⟩
  let μ : Measure (Config V) := finiteGibbsState ω
  let update (σ : Config V) : Measure (Config V) := gibbsUpdate Λ ω σ
  have hm : Measurable update := gibbsUpdate_measure_measurable_finite Λ ω
  have hEval : Measurable (fun σ => update σ A) := (Measure.measurable_coe hA).comp hm
  have hFinite : ∀ᵐ σ ∂μ, update σ A < ∞ :=
    Filter.Eventually.of_forall fun σ =>
      measure_lt_top (gibbsUpdate Λ ω σ : Measure (Config V)) A
  have hFixed : μ.bind update = μ := finiteGibbsState_bind ω Λ
  have hProb :
      (μ A).toReal = ∫ σ, (update σ A).toReal ∂μ := by
    calc
      (μ A).toReal = ((μ.bind update) A).toReal :=
        (congrArg (fun m : Measure (Config V) => (m A).toReal) hFixed).symm
      _ = _ := by
        rw [Measure.bind_apply hA hm.aemeasurable]
        exact (integral_toReal hEval.aemeasurable hFinite).symm
  have hApply (ζ : Config V) :
      (update ζ A).toReal =
        (∑ s : Config Λ, A.indicator (fun _ => (1 : ℝ)) (resample Λ s ζ) *
          Real.exp (localExponent Λ ω (resample Λ s ζ))) /
        (∑ s : Config Λ, Real.exp (localExponent Λ ω (resample Λ s ζ))) := by
    have hWeight (s : Config Λ) :
        (gibbsWeights Λ ω ζ s : ℝ) = Real.exp (localExponent Λ ω (resample Λ s ζ)) :=
      Real.coe_toNNReal _ (Real.exp_pos _).le
    simpa only [hWeight] using gibbsUpdate_apply_weights_real Λ ω ζ A hA
  simpa only [hApply] using hProb

end

end SpinGlass
