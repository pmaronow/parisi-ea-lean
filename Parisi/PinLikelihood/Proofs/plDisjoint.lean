module
public import Parisi.PinLikelihood.Statements.Factor
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.PinLikelihood.Proofs

private def extendZero {I : Type} [DecidableEq I] (T : Finset I) (y : T → ℝ) : I → ℝ :=
  fun c => if h : c ∈ T then y ⟨c, h⟩ else 0

private lemma measurable_extendZero {I : Type} [DecidableEq I] (T : Finset I) :
    Measurable (extendZero T) := by
  refine measurable_pi_iff.mpr fun c => ?_
  by_cases hc : c ∈ T
  · have e : (fun y : T → ℝ => extendZero T y c) = fun y => y ⟨c, hc⟩ := by
      funext y
      simp [extendZero, hc]
    rw [e]
    exact measurable_pi_apply _
  · have e : (fun y : T → ℝ => extendZero T y c) = fun _ => (0 : ℝ) := by
      funext y
      simp [extendZero, hc]
    rw [e]
    exact measurable_const

private lemma measurable_restrict {I : Type} (T : Finset I) :
    Measurable (fun z : I → ℝ => fun i : T => z i) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : I)

private lemma extendZero_restrict {I : Type} [DecidableEq I] (T : Finset I) (z : I → ℝ)
    (c : I) (hc : c ∈ T) : extendZero T (fun i : T => z i) c = z c := by
  simp [extendZero, hc]

private lemma integral_mul_of_indep_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {W H f g : Ω → ℝ} (eW : W = f) (eH : H = g) (hfg : IndepFun f g μ)
    (hW : Integrable W μ) (hg : Measurable g) (hgb : ∀ z, |g z| ≤ 1) :
    Integrable (fun z => W z * H z) μ ∧
      (∫ z, W z * H z ∂μ) = (∫ z, W z ∂μ) * ∫ z, H z ∂μ := by
  rw [eW] at hW
  rw [eW, eH]
  have hprod : Integrable (fun z => f z * g z) μ :=
    hW.mul_bdd (c := 1) hg.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hgb z)
  exact ⟨hprod, hfg.integral_fun_mul_eq_mul_integral hW.aestronglyMeasurable
    hg.aestronglyMeasurable⟩

private lemma factor_pi {I : Type} [Fintype I] [DecidableEq I] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (S : Finset I) (W H : (I → ℝ) → ℝ) (hW : Measurable W)
    (hH : Measurable H) (hWi : Integrable W (Measure.pi fun _ : I => ν))
    (hHb : ∀ z, |H z| ≤ 1) (hWS : ∀ z w, (∀ c ∈ S, z c = w c) → W z = W w)
    (hHS : ∀ z w, (∀ c ∈ Sᶜ, z c = w c) → H z = H w) :
    (∫ z, W z * H z ∂(Measure.pi fun _ : I => ν)) =
      (∫ z, W z ∂(Measure.pi fun _ : I => ν)) * ∫ z, H z ∂(Measure.pi fun _ : I => ν) := by
  have hind : iIndepFun (fun (i : I) (z : I → ℝ) => z i) (Measure.pi fun _ : I => ν) :=
    iIndepFun_pi (μ := fun _ : I => ν) (X := fun _ : I => (id : ℝ → ℝ))
      (fun _ => measurable_id.aemeasurable)
  have hS : IndepFun (fun z (i : ↥S) => z i) (fun z (i : ↥(Sᶜ : Finset I)) => z i)
      (Measure.pi fun _ : I => ν) :=
    hind.indepFun_finset S Sᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  have hφ : Measurable (fun y : ↥S → ℝ => W (extendZero S y)) :=
    hW.comp (measurable_extendZero S)
  have hψ : Measurable (fun y : ↥(Sᶜ : Finset I) → ℝ => H (extendZero Sᶜ y)) :=
    hH.comp (measurable_extendZero Sᶜ)
  have hind2 := hS.comp hφ hψ
  have eW : W = fun z => W (extendZero S (fun i : ↥S => z i)) := by
    funext z
    exact hWS z _ fun c hc => (extendZero_restrict S z c hc).symm
  have eH : H = fun z => H (extendZero Sᶜ (fun i : ↥(Sᶜ : Finset I) => z i)) := by
    funext z
    exact hHS z _ fun c hc => (extendZero_restrict Sᶜ z c hc).symm
  have hψmeas :
      Measurable (fun z : I → ℝ => H (extendZero Sᶜ (fun i : ↥(Sᶜ : Finset I) => z i))) :=
    hψ.comp (measurable_restrict Sᶜ)
  exact (integral_mul_of_indep_eq eW eH hind2 hWi hψmeas (fun z => hHb _)).2

public theorem plDisjoint : Parisi.plDisjointStatement := by
  unfold Parisi.plDisjointStatement
  intro hIid I _ _ S W H hWm hHm hWi hHb hWS hHS
  dsimp only
  rw [hIid I] at hWi ⊢
  have : IsProbabilityMeasure Parisi.standard := by
    unfold Parisi.standard
    infer_instance
  exact factor_pi S W H hWm hHm hWi hHb hWS hHS

end Parisi.PinLikelihood.Proofs
