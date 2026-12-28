module
public import Parisi.Regression.Statements.Sampling

namespace Parisi.Regression.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Parisi Parisi.Local

private theorem fresh_generic {A Z Q M E : Type} [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace Q] [MeasurableSpace M] [MeasurableSpace E]
    (ν : Measure A) (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (L : Measure (A × Q)) (R : A → Measure Q) [∀ x, IsProbabilityMeasure (R x)]
    (hL : ∀ f : A × Q → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂L = ∫⁻ x, ∫⁻ τ, f (x, τ) ∂(R x) ∂ν)
    (J : A → Z → M)
    (hN : Measurable (fun q : (A × Q) × Z => (J q.1.1 q.2, q.1.2)))
    (g : A × Z → E) (hg : Measurable g) (K : E → Measure (M × Q)) (hK : Measurable K)
    (hKg : ∀ w u, K (g (w, u)) = (R w).map (Prod.mk (J w u))) :
    (L.prod ρ).map (fun q : (A × Q) × Z => (J q.1.1 q.2, q.1.2)) =
      ((ν.prod ρ).map g).bind K := by
  have key : ∀ φ : M × Q → ℝ≥0∞, Measurable φ →
      ∫⁻ a, φ a ∂((L.prod ρ).map (fun q : (A × Q) × Z => (J q.1.1 q.2, q.1.2))) =
        ∫⁻ a, φ a ∂(((ν.prod ρ).map g).bind K) := by
    intro φ hφ
    have hφN : Measurable (fun q : (A × Q) × Z => φ (J q.1.1 q.2, q.1.2)) := hφ.comp hN
    have hφK : Measurable (fun y : E => ∫⁻ a, φ a ∂K y) :=
      (Measure.measurable_lintegral hφ).comp hK
    have hmx : ∀ x : A, Measurable (fun p : Q × Z => φ (J x p.2, p.1)) := by
      intro x
      have hpair : Measurable (fun p : Q × Z => ((x, p.1), p.2)) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      exact hφN.comp hpair
    have hL' : ∫⁻ a, φ a ∂((L.prod ρ).map (fun q : (A × Q) × Z => (J q.1.1 q.2, q.1.2))) =
        ∫⁻ x, ∫⁻ τ, ∫⁻ z, φ (J x z, τ) ∂ρ ∂(R x) ∂ν := by
      rw [lintegral_map hφ hN, lintegral_prod _ hφN.aemeasurable,
        hL _ (Measurable.lintegral_prod_right' hφN)]
    have hR' : ∫⁻ a, φ a ∂(((ν.prod ρ).map g).bind K) =
        ∫⁻ x, ∫⁻ z, ∫⁻ τ, φ (J x z, τ) ∂(R x) ∂ρ ∂ν := by
      have hF : Measurable (fun q : A × Z => ∫⁻ a, φ a ∂K (g q)) := hφK.comp hg
      rw [Measure.lintegral_bind hK.aemeasurable hφ.aemeasurable, lintegral_map hφK hg,
        lintegral_prod _ hF.aemeasurable]
      refine lintegral_congr fun w => lintegral_congr fun u => ?_
      rw [hKg, lintegral_map hφ measurable_prodMk_left]
    rw [hL', hR']
    exact lintegral_congr fun x =>
      lintegral_lintegral_swap (f := fun τ z => φ (J x z, τ)) (hmx x).aemeasurable
  refine Measure.ext fun T hT => ?_
  exact (lintegral_indicator_one hT).symm.trans
    ((key _ (measurable_one.indicator hT)).trans (lintegral_indicator_one hT))

private theorem sum_elim_measurable {I : Type} :
    Measurable (fun x : (Features I → ℝ) × (I → ℝ) =>
      Sum.elim (fun j => x.1 (Sum.inl j)) x.2) := by
  refine Measurable.of_eval (fun c => ?_)
  cases c with
  | inl j => exact (measurable_pi_apply (Sum.inl j)).comp measurable_fst
  | inr j => exact (measurable_pi_apply j).comp measurable_snd

private theorem regEnv_measurable {V : Type} (F : (V ⊕ V → ℝ) → (V → ℝ) × (V → ℝ))
    (hF : Measurable F) : Measurable (regEnv F) :=
  Measurable.prodMk
    (Measurable.of_eval fun e => (measurable_pi_apply (Sum.inr e)).comp measurable_fst)
    (hF.comp sum_elim_measurable)

public theorem RegFreshImage : Parisi.RegFreshImageStatement := by
  intro p C s hS hNew hPair hKm hEq
  exact fresh_generic (iid (Features s.U)).toMeasure (iid s.U).toMeasure (regLaw p s)
    (fun x => (replicas (regG (regShift p s) x)).toMeasure)
    (fun f hf => hS.2.2.2.2.1 f hf) (regJ p s) hNew
    (regEnv (regressedPair p.γ (regV p s))) (regEnv_measurable _ hPair)
    (fun y => (replicas (regPhysical p s y)).toMeasure.map (Prod.mk y.2.2)) hKm
    (fun w u => congrArg
      (fun G : Law (Spin s.U) => (replicas G).toMeasure.map
        (Prod.mk (regEnv (regressedPair p.γ (regV p s)) (w, u)).2.2))
      (hEq (w, u)).symm)

end Parisi.Regression.Proofs
