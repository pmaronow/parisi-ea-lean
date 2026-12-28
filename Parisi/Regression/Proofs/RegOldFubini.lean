module
public import Parisi.Regression.Statements.Transfer
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod

namespace Parisi.Regression.Proofs

open MeasureTheory

private noncomputable def lawKernel {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (K : X → Parisi.Law Ω) (hK : Measurable K) : ProbabilityTheory.Kernel X Ω :=
  ⟨fun x => (K x).toMeasure, measurable_subtype_coe.comp hK⟩

private instance lawKernel_isMarkov {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (K : X → Parisi.Law Ω) (hK : Measurable K) :
    ProbabilityTheory.IsMarkovKernel (lawKernel K hK) :=
  ⟨fun x => (K x).2⟩

private theorem stronglyMeasurable_integral_law {X Ω E : Type}
    [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : X → Parisi.Law Ω) (hK : Measurable K) {h : X × Ω → E}
    (hh : StronglyMeasurable h) :
    StronglyMeasurable (fun x => ∫ τ, h (x, τ) ∂(K x).toMeasure) :=
  hh.integral_kernel_prod_right' (κ := lawKernel K hK)

private theorem fubini_core {V E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {G : Parisi.Noise V × (V → ℝ) → Parisi.Law (Parisi.Spin V)}
    (hS : Parisi.regSampling (Parisi.regBase V) G)
    {F : (Parisi.Noise V × (V → ℝ)) × Parisi.RegSample V → E}
    (hF : StronglyMeasurable F)
    (h1 : ∀ x, Integrable (fun τ => F (x, τ)) (Parisi.replicas (G x)).toMeasure)
    (h2 : ∀ z, Integrable
      (fun g => ∫ τ, ‖F ((z, g), τ)‖ ∂(Parisi.replicas (G (z, g))).toMeasure)
      (Parisi.iid V).toMeasure)
    (h3 : Integrable
      (fun z => ∫ g, ∫ τ, ‖F ((z, g), τ)‖ ∂(Parisi.replicas (G (z, g))).toMeasure
        ∂(Parisi.iid V).toMeasure)
      (Parisi.iid (Parisi.Features V)).toMeasure) :
    Integrable F (Parisi.regJoint (Parisi.regBase V) G) ∧
      (∫ z, ∫ g, ∫ τ, F ((z, g), τ) ∂(Parisi.replicas (G (z, g))).toMeasure
          ∂(Parisi.iid V).toMeasure ∂(Parisi.iid (Parisi.Features V)).toMeasure) =
        ∫ y, F y ∂(Parisi.regJoint (Parisi.regBase V) G) := by
  obtain ⟨-, hK, -, -, -, hE⟩ := hS

  have hψm : StronglyMeasurable (fun x => ∫ τ, F (x, τ) ∂(Parisi.replicas (G x)).toMeasure) :=
    stronglyMeasurable_integral_law (fun x => Parisi.replicas (G x)) hK hF
  have hφm : StronglyMeasurable
      (fun x => ∫ τ, ‖F (x, τ)‖ ∂(Parisi.replicas (G x)).toMeasure) :=
    stronglyMeasurable_integral_law (fun x => Parisi.replicas (G x)) hK hF.norm

  have hφint : Integrable (fun x => ∫ τ, ‖F (x, τ)‖ ∂(Parisi.replicas (G x)).toMeasure)
      (Parisi.regBase V) := by
    refine (integrable_prod_iff hφm.aestronglyMeasurable).2 ⟨ae_of_all _ h2, ?_⟩
    refine h3.congr (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun g => ?_))
    exact (Real.norm_of_nonneg (integral_nonneg fun τ => norm_nonneg _)).symm

  have hFint : Integrable F (Parisi.regJoint (Parisi.regBase V) G) :=
    (hE E F hF).1.mpr ⟨ae_of_all _ h1, hφint⟩
  have hEq := (hE E F hF).2 hFint

  have hψint : Integrable (fun x => ∫ τ, F (x, τ) ∂(Parisi.replicas (G x)).toMeasure)
      (Parisi.regBase V) :=
    hφint.mono' hψm.aestronglyMeasurable (ae_of_all _ fun x => norm_integral_le_integral_norm _)
  refine ⟨hFint, ?_⟩
  rw [hEq]
  exact (integral_prod _ hψint).symm

public theorem RegOldFubini : Parisi.RegOldFubiniStatement := by
  intro p C s hS hM E _ _ _ f hf hN
  obtain ⟨h1, h2, h3⟩ := hN
  have hF : StronglyMeasurable (fun y => f (Parisi.regOldMap p s y)) :=
    hf.comp_measurable hM
  exact fubini_core hS hF h1 h2 h3

end Parisi.Regression.Proofs
