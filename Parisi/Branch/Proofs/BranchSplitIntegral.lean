module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open MeasureTheory

private theorem pf_integrable_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ z, ‖f z‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ hC)

private theorem pf_norm_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (g : α → ℂ) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    ‖∫ z, g z ∂μ‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all μ hC)
  simpa using h

private theorem pf_sm_inner {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure γ) [SFinite ν] {f : α × β × γ → ℂ}
    (hf : Measurable f) :
    StronglyMeasurable (fun p : α × β => ∫ h, f (p.1, p.2, h) ∂ν) := by
  have hm : Measurable (fun q : (α × β) × γ => f (q.1.1, q.1.2, q.2)) := by
    have hp : Measurable (fun q : (α × β) × γ => ((q.1.1, q.1.2, q.2) : α × β × γ)) := by
      fun_prop
    exact hf.comp hp
  have key : StronglyMeasurable
      (Function.uncurry (fun (p : α × β) (h : γ) => f (p.1, p.2, h))) :=
    hm.stronglyMeasurable
  exact key.integral_prod_right

private theorem pf_sm_outer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {F : α × β → ℂ} (hF : StronglyMeasurable F) :
    StronglyMeasurable (fun a : α => ∫ g, F (a, g) ∂ν) := by
  have key : StronglyMeasurable (Function.uncurry (fun (a : α) (g : β) => F (a, g))) := hF
  exact key.integral_prod_right

private theorem pf_core {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    (μA : Measure A) (μG : Measure G) (γ : Measure ℝ)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μG] [IsProbabilityMeasure γ]
    {f : A × G × ℝ → ℂ} (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    (∀ a g, Integrable (fun h => f (a, g, h)) γ) ∧
    (∀ a, Integrable (fun g => ∫ h, f (a, g, h) ∂γ) μG) ∧
    Integrable (fun a => ∫ g, ∫ h, f (a, g, h) ∂γ ∂μG) μA ∧
    ∫ q, f q ∂(μA.prod (μG.prod γ)) = ∫ a, ∫ g, ∫ h, f (a, g, h) ∂γ ∂μG ∂μA := by
  have hsec : ∀ a g, Measurable (fun h : ℝ => f (a, g, h)) := by
    intro a g
    have hp : Measurable (fun h : ℝ => ((a, g, h) : A × G × ℝ)) := by fun_prop
    exact hf.comp hp
  have hF : StronglyMeasurable (fun p : A × G => ∫ h, f (p.1, p.2, h) ∂γ) :=
    pf_sm_inner γ hf
  have hFbd : ∀ p : A × G, ‖∫ h, f (p.1, p.2, h) ∂γ‖ ≤ C := fun p =>
    pf_norm_bdd γ (fun h => f (p.1, p.2, h)) C (fun h => hC _)
  have hGm : ∀ a : A, Measurable (fun g : G => ∫ h, f (a, g, h) ∂γ) := by
    intro a
    have hp : Measurable (fun g : G => ((a, g) : A × G)) := by fun_prop
    exact hF.measurable.comp hp
  have hG1 : ∀ a : A, Integrable (fun g : G => ∫ h, f (a, g, h) ∂γ) μG := by
    intro a
    exact pf_integrable_bdd (hGm a) C (fun g => hFbd (a, g))
  have hA : StronglyMeasurable (fun a : A => ∫ g, ∫ h, f (a, g, h) ∂γ ∂μG) :=
    pf_sm_outer μG hF
  have hA1 : Integrable (fun a : A => ∫ g, ∫ h, f (a, g, h) ∂γ ∂μG) μA := by
    refine pf_integrable_bdd hA.measurable C (fun a => ?_)
    exact pf_norm_bdd μG (fun g => ∫ h, f (a, g, h) ∂γ) C (fun g => hFbd (a, g))
  have hfint : Integrable f (μA.prod (μG.prod γ)) := pf_integrable_bdd hf C hC
  have heq : ∫ q, f q ∂(μA.prod (μG.prod γ)) = ∫ a, ∫ g, ∫ h, f (a, g, h) ∂γ ∂μG ∂μA := by
    rw [integral_prod f hfint]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    have hp : Measurable (fun r : G × ℝ => ((a, r) : A × (G × ℝ))) := by fun_prop
    have hsa : Measurable (fun r : G × ℝ => f (a, r)) := hf.comp hp
    exact integral_prod (fun r : G × ℝ => f (a, r))
      (pf_integrable_bdd hsa C (fun r => hC _))
  exact ⟨fun a g => pf_integrable_bdd (hsec a g) C (fun h => hC _), hG1, hA1, heq⟩

public theorem BranchSplitIntegral : Parisi.BranchSplitIntegralStatement := by
  unfold Parisi.BranchSplitIntegralStatement
  intro n x hsplit f C hf hC
  have hmp : MeasurePreserving x.parts x.μZ
      (x.μA.prod (x.μG.prod (Parisi.Branch.gauss x.d.p))) := hsplit
  have : IsProbabilityMeasure (Parisi.Branch.gauss x.d.p) := by
    unfold Parisi.Branch.gauss
    infer_instance
  obtain ⟨k1, k2, k3, k4⟩ := pf_core x.μA x.μG (Parisi.Branch.gauss x.d.p) hf C hC
  have hPint : Integrable f (x.μA.prod (x.μG.prod (Parisi.Branch.gauss x.d.p))) :=
    pf_integrable_bdd hf C hC
  have hchg : ∫ z, f (x.parts z) ∂x.μZ =
      ∫ q, f q ∂(x.μA.prod (x.μG.prod (Parisi.Branch.gauss x.d.p))) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable).symm
  refine ⟨(hmp.integrable_comp hf.aestronglyMeasurable).mpr hPint, ?_, ?_⟩
  · unfold Parisi.Branch.Site.goodField Parisi.Branch.Site.sections
    exact ⟨k1, k2, k3⟩
  · exact hchg.trans k4

end Parisi.Branch.Proofs
