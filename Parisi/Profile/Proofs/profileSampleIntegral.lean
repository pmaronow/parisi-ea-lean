module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

noncomputable section

private def replicaKernel (V : Type) [Fintype V]
    (hm : Measurable (Parisi.replicas (X := Parisi.Spin V))) :
    Kernel (Parisi.Law (Parisi.Spin V)) (ℕ → Parisi.Spin V) :=
  ⟨fun G => (Parisi.replicas G).toMeasure, measurable_subtype_coe.comp hm⟩

private instance replicaKernel_markov (V : Type) [Fintype V]
    (hm : Measurable (Parisi.replicas (X := Parisi.Spin V))) :
    IsMarkovKernel (replicaKernel V hm) :=
  ⟨fun G => (Parisi.replicas G).2⟩

private lemma profileSample_eq_comp {V : Type} [Fintype V] (P : Parisi.Ensemble V)
    (hm : Measurable (Parisi.replicas (X := Parisi.Spin V))) :
    Parisi.profileSample P = (replicaKernel V hm ∘ₖ Kernel.const Unit P.toMeasure) () := by
  rw [Kernel.comp_apply, Kernel.const_apply]
  rfl

private lemma profileSample_isProb {V : Type} [Fintype V] (P : Parisi.Ensemble V)
    (hm : Measurable (Parisi.replicas (X := Parisi.Spin V))) :
    IsProbabilityMeasure (Parisi.profileSample P) := by
  have : IsProbabilityMeasure P.toMeasure := P.2
  exact isProbabilityMeasure_bind (m := P.toMeasure)
    (f := fun G => (Parisi.replicas G).toMeasure)
    (measurable_subtype_coe.comp hm).aemeasurable
    (Filter.Eventually.of_forall fun G => (Parisi.replicas G).2)

private lemma continuous_bound {V : Type} [Fintype V] {F : (ℕ → Parisi.Spin V) → ℝ}
    (hF : Continuous F) : ∃ C : ℝ, ∀ σ, ‖F σ‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := ℕ → Parisi.Spin V)).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨C, fun σ => hC σ (Set.mem_univ σ)⟩

public theorem profileSampleIntegral : Parisi.profileSampleIntegralStatement := by
  intro V _ P hm
  have : IsProbabilityMeasure P.toMeasure := P.2
  have hprob := profileSample_isProb P hm
  refine ⟨hprob, fun F hF => ?_⟩
  have := hprob
  have hFint : Integrable F (Parisi.profileSample P) :=
    hF.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport F) (Set.subset_univ _))
  obtain ⟨C, hC⟩ := continuous_bound hF
  have hinner : ∀ G : Parisi.Law (Parisi.Spin V),
      ‖∫ σ, F σ ∂(Parisi.replicas G).toMeasure‖ ≤ C := by
    intro G
    have h := norm_integral_le_of_norm_le_const (μ := (Parisi.replicas G).toMeasure) (f := F)
      (C := C) (Filter.Eventually.of_forall fun σ => hC σ)
    simpa using h
  have hSM : StronglyMeasurable fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, F σ ∂(replicaKernel V hm) G :=
    StronglyMeasurable.integral_kernel (κ := replicaKernel V hm) hF.measurable.stronglyMeasurable
  have hint2 : Integrable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, F σ ∂(Parisi.replicas G).toMeasure) P.toMeasure :=
    Integrable.of_bound hSM.aestronglyMeasurable C (Filter.Eventually.of_forall hinner)
  have hFsample : Integrable F ((replicaKernel V hm ∘ₖ Kernel.const Unit P.toMeasure) ()) := by
    rw [← profileSample_eq_comp P hm]
    exact hFint
  refine ⟨hFint, hint2, ?_⟩
  rw [profileSample_eq_comp P hm, Kernel.integral_comp hFsample, Kernel.const_apply]
  rfl

end

end Parisi.Profile.Proofs
