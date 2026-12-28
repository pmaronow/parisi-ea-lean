module
public import Parisi.SwapRemainder.Statements.Law

namespace Parisi.SwapRemainder.Proofs

open MeasureTheory Parisi.Spatial

public theorem SRMix : Parisi.SRMixStatement := by
  unfold Parisi.SRMixStatement
  intro Ω _ μ _ d L P hint hfib

  have hrep : ∀ (n : ℕ) (U : Test d L), First n U →
      (fun ω => ∫ σ, U σ ∂(P ω).toMeasure) =
        fun ω => ∑ z : SRTuple d L n, (P ω).toMeasure.real (sRFiber z) * U (sRFill z) :=
    fun n U hU => funext fun ω => hfib n ω U hU

  have eval : ∀ (n : ℕ) (U : Test d L), First n U →
      (∫ ω, ∫ σ, U σ ∂(P ω).toMeasure ∂μ) =
        ∑ z : SRTuple d L n, (∫ ω, (P ω).toMeasure.real (sRFiber z) ∂μ) * U (sRFill z) := by
    intro n U hU
    rw [hrep n U hU, integral_finsetSum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_mul_const]
    · intro z _
      exact (hint n z).mul_const _
  refine ⟨fun n U hU => ?_, ?_⟩
  · rw [hrep n U hU]
    exact integrable_finsetSum _ fun z _ => (hint n z).mul_const _
  · unfold Parisi.sRFinite
    intro n
    refine ⟨fun z => ∫ ω, (P ω).toMeasure.real (sRFiber z) ∂μ, fun z => ?_, ?_,
      fun U hU => eval n U hU⟩
    · exact integral_nonneg fun ω => measureReal_nonneg
    · have h1 : (∫ ω, ∫ σ, (1 : ℝ) ∂(P ω).toMeasure ∂μ) =
          ∑ z : SRTuple d L n, (∫ ω, (P ω).toMeasure.real (sRFiber z) ∂μ) * 1 :=
        eval n (fun _ => 1) (fun _ _ _ => rfl)
      have hL : (∫ ω, ∫ σ, (1 : ℝ) ∂(P ω).toMeasure ∂μ) = 1 := by
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [hL] at h1
      simp only [mul_one] at h1
      exact h1.symm

end Parisi.SwapRemainder.Proofs
