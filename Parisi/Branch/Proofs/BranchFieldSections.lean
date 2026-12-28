module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

open MeasureTheory

private lemma gauss_isProb (p : Parameters) :
    IsProbabilityMeasure (Parisi.Branch.gauss p) := by
  unfold Parisi.Branch.gauss
  infer_instance

private lemma norm_integral_le_one {β : Type} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (F : β → ℂ) (B : ℝ) (hB : ∀ b, ‖F b‖ ≤ B) :
    ‖∫ b, F b ∂ν‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := F) (C := B) (ae_of_all _ hB)
  simpa using h

private lemma integrable_of_bdd {β : Type} [MeasurableSpace β] (ν : Measure β)
    [IsFiniteMeasure ν] (F : β → ℂ) (hF : StronglyMeasurable F) (B : ℝ)
    (hB : ∀ b, ‖F b‖ ≤ B) : Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)

public theorem BranchFieldSections : Parisi.BranchFieldSectionsStatement := by
  unfold Parisi.BranchFieldSectionsStatement
  intro n x f B hmeas hbd
  unfold Parisi.Branch.Site.goodField Parisi.Branch.Site.sections
  have : IsProbabilityMeasure (Parisi.Branch.gauss x.d.p) := gauss_isProb x.d.p

  have hSM : StronglyMeasurable (fun q : (x.A × x.G) × ℝ => f q.1.1 q.1.2 q.2) :=
    hmeas.stronglyMeasurable

  have hinner : StronglyMeasurable
      (fun p : x.A × x.G => ∫ h, f p.1 p.2 h ∂Parisi.Branch.gauss x.d.p) :=
    StronglyMeasurable.integral_prod_right
      (f := fun (p : x.A × x.G) (h : ℝ) => f p.1 p.2 h) hSM

  have hfa : ∀ a g, Measurable (f a g) := fun a g => by
    have hj : Measurable (fun h : ℝ => ((a, g), h)) :=
      measurable_const.prodMk measurable_id
    exact hmeas.comp hj

  have hin : ∀ a g, ‖∫ h, f a g h ∂Parisi.Branch.gauss x.d.p‖ ≤ B :=
    fun a g => norm_integral_le_one _ (f a g) B (fun h => hbd a g h)

  have hfi : ∀ a g, Integrable (f a g) (Parisi.Branch.gauss x.d.p) := fun a g =>
    integrable_of_bdd _ (f a g) (hfa a g).stronglyMeasurable B (fun h => hbd a g h)
  refine ⟨hfi, ?_, ?_⟩
  ·
    intro a
    have hc : Measurable (fun g : x.G => (a, g)) := measurable_const.prodMk measurable_id
    have hS : StronglyMeasurable (fun g : x.G => ∫ h, f a g h ∂Parisi.Branch.gauss x.d.p) :=
      hinner.comp_measurable hc
    exact integrable_of_bdd x.μG (fun g => ∫ h, f a g h ∂Parisi.Branch.gauss x.d.p) hS B
      (fun g => hin a g)
  ·
    have hS2 : StronglyMeasurable
        (fun a : x.A => ∫ g, ∫ h, f a g h ∂Parisi.Branch.gauss x.d.p ∂x.μG) :=
      StronglyMeasurable.integral_prod_right
        (f := fun (a : x.A) (g : x.G) => ∫ h, f a g h ∂Parisi.Branch.gauss x.d.p) hinner
    exact integrable_of_bdd x.μA
      (fun a => ∫ g, ∫ h, f a g h ∂Parisi.Branch.gauss x.d.p ∂x.μG) hS2 B
      (fun a => norm_integral_le_one x.μG (fun g => ∫ h, f a g h ∂Parisi.Branch.gauss x.d.p) B
        (fun g => hin a g))

end Parisi.Branch.Proofs
