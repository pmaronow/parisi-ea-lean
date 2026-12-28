module
public import Parisi.Regression.Statements.Comparison
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Parisi.Regression.Proofs

open MeasureTheory ProbabilityTheory

private theorem regReplicas_measurable (hR : Parisi.Contracts.ReplicasStatement) (V : Type) :
    Measurable (Parisi.replicas (X := Parisi.Spin V)) := by
  unfold Parisi.Contracts.ReplicasStatement at hR
  exact (hR.1 (Parisi.Spin V)).1

private theorem regReplicas_markov (hR : Parisi.Contracts.ReplicasStatement) (V : Type) :
    ∃ κ : Kernel (Parisi.Law (Parisi.Spin V)) (Parisi.RegSample V),
      (∀ G, κ G = (Parisi.replicas G).toMeasure) ∧ IsMarkovKernel κ := by
  have hκ : Measurable (fun G : Parisi.Law (Parisi.Spin V) => (Parisi.replicas G).toMeasure) :=
    measurable_subtype_coe.comp (regReplicas_measurable hR V)
  refine ⟨⟨fun G => (Parisi.replicas G).toMeasure, hκ⟩, fun G => rfl, ?_⟩
  exact ⟨fun G => (Parisi.replicas G).property⟩

private theorem regTestAt_bounded (hR : Parisi.Contracts.ReplicasStatement) (V : Type)
    (T : Parisi.RegSample V → ℂ) (M : ℝ) (hT : Parisi.regBounded T M) :
    Parisi.regBounded (Parisi.regTestAt T) M := by
  obtain ⟨hTm, hM, hTb⟩ := hT
  refine ⟨?_, hM, ?_⟩
  · obtain ⟨κ, hκeq, hmk⟩ := regReplicas_markov hR V
    have hS : StronglyMeasurable (fun G => ∫ τ, T τ ∂(κ G)) :=
      hTm.stronglyMeasurable.integral_kernel
    have hfun : (fun G : Parisi.Law (Parisi.Spin V) => ∫ τ, T τ ∂(κ G)) =
        Parisi.regTestAt T := by
      funext G
      rw [hκeq G]
      rfl
    rw [← hfun]
    exact hS.measurable
  · intro G
    unfold Parisi.regTestAt
    have h : ‖∫ τ, T τ ∂(Parisi.replicas G).toMeasure‖ ≤
        M * (Parisi.replicas G).toMeasure.real Set.univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun τ => hTb τ))
    have hone : (Parisi.replicas G).toMeasure.real Set.univ = 1 := by
      simp [Measure.real]
    rw [hone, mul_one] at h
    exact h

public theorem RegTestAt : Parisi.RegTestAtStatement := by
  unfold Parisi.RegTestAtStatement
  intro hR V T M hT
  exact regTestAt_bounded hR V T M hT

end Parisi.Regression.Proofs
