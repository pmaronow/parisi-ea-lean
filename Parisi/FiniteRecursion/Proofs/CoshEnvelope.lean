module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

open Parisi.FiniteRecursion Parisi.Cascade

private theorem linear_measurable_of_sqrt {r : ℕ} (d : Fin r → ℝ) :
    Measurable (fun y : Fin r → ℝ => linear d y) := by
  unfold linear
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

private theorem offer_measurable_of_lipschitz {r : ℕ} (d : Fin r → ℝ) (u : ℝ)
    (hlip : LipschitzWith 1 Parisi.Cascade.terminal) :
    Measurable (offer d u) := by
  have hc : Continuous Parisi.Cascade.terminal := hlip.continuous
  exact hc.measurable.comp (measurable_const.add (linear_measurable_of_sqrt d))

private theorem offer_bound_of_terminal {r : ℕ} (d : Fin r → ℝ) (u : ℝ)
    (hbound : ∀ v : ℝ, 0 ≤ Parisi.Cascade.terminal v ∧
      Parisi.Cascade.terminal v ≤ Real.log 2 + |v|) (y : Fin r → ℝ) :
    |offer d u y| ≤ Real.log 2 + |u| + ∑ i, |Real.sqrt (d i) * y i| := by
  have hnn : 0 ≤ Parisi.Cascade.terminal (u + linear d y) := (hbound _).1
  have h1 : |offer d u y| = Parisi.Cascade.terminal (u + linear d y) :=
    abs_of_nonneg hnn
  have h2 : Parisi.Cascade.terminal (u + linear d y) ≤
      Real.log 2 + |u + linear d y| := (hbound _).2
  have h3 : |u + linear d y| ≤ |u| + |linear d y| := abs_add_le _ _
  have h4 : |linear d y| ≤ ∑ i, |Real.sqrt (d i) * y i| := by
    unfold linear
    exact Finset.abs_sum_le_sum_abs _ _
  rw [h1]
  linarith

public theorem CoshEnvelope : Parisi.FiniteRecursion.CoshEnvelopeStatement := by
  unfold Parisi.FiniteRecursion.CoshEnvelopeStatement
  intro hterm hmgf r d u
  unfold Parisi.FiniteRecursion.TerminalBoundStatement at hterm
  unfold Parisi.FiniteRecursion.NormalMomentStatement at hmgf
  obtain ⟨hlip, hbound⟩ := hterm
  unfold Parisi.Cascade.MarkEnvelope
  refine ⟨offer_measurable_of_lipschitz d u hlip, Real.log 2 + |u|,
    fun i y => |Real.sqrt (d i) * y|, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun y => abs_nonneg _, ?_⟩
    · exact (continuous_const.mul continuous_id).abs.measurable
    · exact (hmgf (Real.sqrt (d i))).2.2
  · intro y
    exact offer_bound_of_terminal d u hbound y

end Parisi.FiniteRecursion.Proofs
