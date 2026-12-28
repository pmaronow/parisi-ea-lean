module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set
open Parisi

private lemma sum_mul_avg {κ ι : Type} [Fintype κ] [Fintype ι] (e : κ → ℝ)
    (h : ι → κ → ℝ) (N : ℝ) :
    ∑ σ, e σ * ((∑ τ, h τ σ) / N) = (∑ τ, ∑ σ, e σ * h τ σ) / N := by
  simp only [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

private lemma exp_facts {p : Parameters} {d : Dim} {L : Side} {s : ℝ}
    (hpf : Parisi.Spatial.pathFacts p d L) (hs : s ∈ Icc (0 : ℝ) 1) (σ : Spin (Torus d L)) :
    Continuous (Parisi.Spatial.potential p s σ) ∧
    Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Real.exp (Parisi.Spatial.pathLog p s z σ))
      (iid (Parisi.Spatial.Inputs d L)).toMeasure := by
  unfold Parisi.Spatial.pathFacts at hpf
  have h := (hpf.1 s hs).2 σ
  exact ⟨h.1.continuous, h.2.2⟩

private lemma integrable_term {p : Parameters} {d : Dim} {L : Side} {s : ℝ}
    (hpf : Parisi.Spatial.pathFacts p d L) (hs : s ∈ Icc (0 : ℝ) 1)
    {f : Parisi.ST.Obs d L} (hmeas : Measurable (Function.uncurry f)) {B : ℝ}
    (hB : ∀ w σ, |f w σ| ≤ B) (τ σ₀ : Spin (Torus d L)) :
    Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Real.exp (Parisi.Spatial.pathLog p s z σ₀) *
        Parisi.ST.liftObs (fun w σ => f (Parisi.Local.gaugeNoise τ w)
          (Parisi.Local.spinProduct τ σ)) z σ₀)
      (iid (Parisi.Spatial.Inputs d L)).toMeasure := by
  obtain ⟨hcont, hexp⟩ := exp_facts hpf hs σ₀
  have hsum : Continuous (fun z : Parisi.Spatial.Inputs d L → ℝ => ∑ i, z i ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hlog : Continuous (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.Spatial.pathLog p s z σ₀) := by
    have heq : (fun z : Parisi.Spatial.Inputs d L → ℝ => Parisi.Spatial.pathLog p s z σ₀) =
        fun z => (∑ i, z i ^ 2) / 2 - Parisi.Spatial.potential p s σ₀ z := by
      funext z
      unfold Parisi.Spatial.potential
      ring
    rw [heq]
    exact (hsum.div_const 2).sub hcont
  have hmExp : Measurable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Real.exp (Parisi.Spatial.pathLog p s z σ₀)) :=
    (Real.continuous_exp.comp hlog).measurable
  have hnp : Measurable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.Spatial.noisePart z) :=
    Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)
  have hgn : Measurable (fun w : Parisi.Noise (Torus d L) =>
      Parisi.Local.gaugeNoise τ w) := by
    unfold Parisi.Local.gaugeNoise
    exact Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply j)
  have hlift : Measurable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.ST.liftObs (fun w σ => f (Parisi.Local.gaugeNoise τ w)
        (Parisi.Local.spinProduct τ σ)) z σ₀) :=
    hmeas.comp ((hgn.comp hnp).prodMk measurable_const)
  have hprod : Measurable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Real.exp (Parisi.Spatial.pathLog p s z σ₀) *
        Parisi.ST.liftObs (fun w σ => f (Parisi.Local.gaugeNoise τ w)
          (Parisi.Local.spinProduct τ σ)) z σ₀) :=
    hmExp.mul hlift
  refine Integrable.mono' (hexp.mul_const B) hprod.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (hB (Parisi.Local.gaugeNoise τ (Parisi.Spatial.noisePart z))
      (Parisi.Local.spinProduct τ σ₀)) (Real.exp_pos _).le

public theorem StGaugeMean : Parisi.StGaugeMeanStatement := by
  intro p d L hpf hstable f hmeas hbdd
  unfold Parisi.ST.MeanId
  intro s hs
  have hst := (hstable s hs f hmeas hbdd).1
  obtain ⟨B, hB⟩ := hbdd
  have hne : Nonempty (Spin (Torus d L)) := ⟨fun _ => true⟩
  have hN : (Fintype.card (Spin (Torus d L)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hint : ∀ τ : Spin (Torus d L), Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      ∑ σ, Real.exp (Parisi.Spatial.pathLog p s z σ) *
        Parisi.ST.liftObs (fun w σ' => f (Parisi.Local.gaugeNoise τ w)
          (Parisi.Local.spinProduct τ σ')) z σ)
      (iid (Parisi.Spatial.Inputs d L)).toMeasure :=
    fun τ => integrable_finsetSum Finset.univ fun σ _ => integrable_term hpf hs hmeas hB τ σ
  have h1 : ∀ z : Parisi.Spatial.Inputs d L → ℝ,
      ∑ σ, Real.exp (Parisi.Spatial.pathLog p s z σ) *
          Parisi.ST.liftObs (Parisi.ST.gauged f) z σ =
        (∑ τ, ∑ σ, Real.exp (Parisi.Spatial.pathLog p s z σ) *
          Parisi.ST.liftObs (fun w σ' => f (Parisi.Local.gaugeNoise τ w)
            (Parisi.Local.spinProduct τ σ')) z σ) /
          (Fintype.card (Spin (Torus d L)) : ℝ) := fun z =>
    sum_mul_avg (fun σ => Real.exp (Parisi.Spatial.pathLog p s z σ))
      (fun τ σ => Parisi.ST.liftObs (fun w σ' => f (Parisi.Local.gaugeNoise τ w)
        (Parisi.Local.spinProduct τ σ')) z σ)
      (Fintype.card (Spin (Torus d L)) : ℝ)
  have key : Parisi.Spatial.pathMean p s (Parisi.ST.liftObs (Parisi.ST.gauged f)) =
      (∑ τ, Parisi.Spatial.pathMean p s (Parisi.ST.liftObs
        (fun w σ' => f (Parisi.Local.gaugeNoise τ w) (Parisi.Local.spinProduct τ σ')))) /
        (Fintype.card (Spin (Torus d L)) : ℝ) := by
    unfold Parisi.Spatial.pathMean
    simp only [h1]
    rw [integral_div, integral_finsetSum Finset.univ (fun τ _ => hint τ)]
  have hsum : ∑ τ : Spin (Torus d L), Parisi.Spatial.pathMean p s (Parisi.ST.liftObs
      (fun w σ' => f (Parisi.Local.gaugeNoise τ w) (Parisi.Local.spinProduct τ σ'))) =
      ∑ _τ : Spin (Torus d L), Parisi.Spatial.pathMean p s (Parisi.ST.liftObs f) :=
    Finset.sum_congr rfl fun τ _ => hst τ
  rw [key, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN, one_mul]

end Parisi.SingleTransfer.Proofs
