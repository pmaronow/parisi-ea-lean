module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set
open Parisi Parisi.ST Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma measurable_shiftW (a : Torus d L) : Measurable (shiftW a : W d L → W d L) :=
  Measurable.of_eval fun i => measurable_pi_apply (shiftCol a i)

private lemma measurable_shiftX (a : Torus d L) : Measurable (shiftX a : X d L → X d L) :=
  Measurable.of_eval fun x => measurable_pi_apply (a + x)

private lemma measurable_noisePart :
    Measurable (noisePart : (Inputs d L → ℝ) → Noise (Torus d L)) :=
  Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)

private lemma measurable_uncurry_of_cont {f : Obs d L}
    (hc : ∀ σ : X d L, Continuous fun w => f w σ) :
    Measurable (Function.uncurry f) :=
  measurable_from_prod_countable_left fun σ => (hc σ).measurable

private lemma measurable_lift {g : Obs d L} (hg : Measurable (Function.uncurry g))
    (σ : X d L) : Measurable (fun z : Inputs d L → ℝ => g (noisePart z) σ) :=
  hg.comp (measurable_noisePart.prodMk measurable_const)

private lemma measurable_translated {f : Obs d L} (hf : Measurable (Function.uncurry f))
    (a : Torus d L) : Measurable (Function.uncurry (translated f a)) :=
  hf.comp (((measurable_shiftW a).comp measurable_fst).prodMk
    ((measurable_shiftX a).comp measurable_snd))

private lemma measurable_total {f : Obs d L} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (total f)) := by
  have h : Function.uncurry (total f) =
      fun q => ∑ a : Torus d L, Function.uncurry (translated f a) q := rfl
  rw [h]
  exact Finset.measurable_sum _ fun a _ => measurable_translated hf a

private lemma bdd_translated {f : Obs d L} (h : Bdd f) (a : Torus d L) :
    Bdd (translated f a) := by
  unfold Bdd at h ⊢
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun w σ => hB _ _⟩

private lemma measurable_exp_pathLog {p : Parameters} {s : ℝ}
    (hp : pathFacts p d L) (hs : s ∈ Icc (0 : ℝ) 1) (σ : X d L) :
    Measurable (fun z : Inputs d L → ℝ => Real.exp (pathLog p s z σ)) := by
  have hc : Continuous (potential p s σ) := ((hp.1 s hs).2 σ).1.continuous
  have heq : (fun z : Inputs d L → ℝ => pathLog p s z σ) =
      fun z => (∑ i, z i ^ 2) / 2 - potential p s σ z := by
    funext z
    unfold potential
    ring
  have hcl : Continuous (fun z : Inputs d L → ℝ => pathLog p s z σ) := by
    rw [heq]
    exact (by fun_prop : Continuous fun z : Inputs d L → ℝ => (∑ i, z i ^ 2) / 2).sub hc
  exact (Real.continuous_exp.comp hcl).measurable

private lemma integrable_lift {p : Parameters} {s : ℝ} (hp : pathFacts p d L)
    (hs : s ∈ Icc (0 : ℝ) 1) {g : Obs d L} (hg : Measurable (Function.uncurry g))
    (hb : Bdd g) :
    Integrable (fun z : Inputs d L → ℝ =>
      ∑ σ : X d L, Real.exp (pathLog p s z σ) * liftObs g z σ)
      (iid (Inputs d L)).toMeasure := by
  obtain ⟨B, hB⟩ := hb
  have hmeas : Measurable (fun z : Inputs d L → ℝ =>
      ∑ σ : X d L, Real.exp (pathLog p s z σ) * liftObs g z σ) :=
    Finset.measurable_sum _ fun σ _ =>
      (measurable_exp_pathLog hp hs σ).mul (measurable_lift hg σ)
  have hdom : Integrable (fun z : Inputs d L → ℝ =>
      ∑ σ : X d L, B * Real.exp (pathLog p s z σ)) (iid (Inputs d L)).toMeasure :=
    integrable_finsetSum _ fun σ _ =>
      ((((hp.1 s hs).2 σ).2.2).const_mul B)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have hexp := Real.exp_pos (pathLog p s z σ)
  rw [abs_mul, abs_of_pos hexp, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB _ _) hexp.le

public theorem StTotalMean : Parisi.StTotalMeanStatement := by
  unfold Parisi.StTotalMeanStatement
  intro p d L hp hst f b hbdd hsm
  have hf : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_cont fun σ => (hsm.1 σ).continuous
  refine ⟨measurable_total hf, ?_⟩
  unfold MeanId
  intro s hs
  have hstab := hst s hs f hf hbdd
  have hint : ∀ a : Torus d L, Integrable (fun z : Inputs d L → ℝ =>
      ∑ σ : X d L, Real.exp (pathLog p s z σ) * liftObs (translated f a) z σ)
      (iid (Inputs d L)).toMeasure :=
    fun a => integrable_lift hp hs (measurable_translated hf a) (bdd_translated hbdd a)
  have hpoint : ∀ z : Inputs d L → ℝ,
      ∑ σ : X d L, Real.exp (pathLog p s z σ) * liftObs (total f) z σ =
      ∑ a : Torus d L, ∑ σ : X d L, Real.exp (pathLog p s z σ) * liftObs (translated f a) z σ := by
    intro z
    simp only [liftObs, total, Finset.mul_sum]
    exact Finset.sum_comm
  calc pathMean p s (liftObs (total f))
      = ∫ z, ∑ a : Torus d L, ∑ σ : X d L, Real.exp (pathLog p s z σ) *
          liftObs (translated f a) z σ ∂(iid (Inputs d L)).toMeasure :=
        integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑ a : Torus d L, ∫ z, ∑ σ : X d L, Real.exp (pathLog p s z σ) *
          liftObs (translated f a) z σ ∂(iid (Inputs d L)).toMeasure :=
        integral_finsetSum _ fun a _ => hint a
    _ = ∑ a : Torus d L, pathMean p s (liftObs f) :=
        Finset.sum_congr rfl fun a _ => hstab.2 a
    _ = nSites d L * pathMean p s (liftObs f) := by
        simp [nSites, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Parisi.SingleTransfer.Proofs
