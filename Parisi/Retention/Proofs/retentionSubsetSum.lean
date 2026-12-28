module
public import Parisi.Retention.Statements.Measurable

namespace Parisi.Retention.Proofs

private theorem subsetSum_term_measurable {V : Type} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ → ℝ) (hf : ∀ s, Measurable (f s)) (s : Finset V) :
    Measurable (fun α : ℝ => if s.Nonempty then
      Parisi.Local.bernoulliMass α s * (s.card : ℝ) / (α * (Fintype.card V : ℝ)) * f s α
      else 0) := by
  by_cases hs : s.Nonempty
  · simp only [hs, ite_true]
    unfold Parisi.Local.bernoulliMass
    have hpow : Measurable (fun α : ℝ => α ^ s.card) := measurable_id.pow_const _
    have hcomp : Measurable (fun α : ℝ => (1 - α) ^ (Fintype.card V - s.card)) :=
      (measurable_const.sub measurable_id).pow_const _
    have hnum : Measurable (fun α : ℝ => α ^ s.card * (1 - α) ^ (Fintype.card V - s.card)
        * (s.card : ℝ)) :=
      (hpow.mul hcomp).mul measurable_const
    have hden : Measurable (fun α : ℝ => α * (Fintype.card V : ℝ)) :=
      measurable_id.mul measurable_const
    exact (hnum.div hden).mul (hf s)
  · simp [hs]

public theorem retentionSubsetSum : Parisi.retentionSubsetSumStatement := by
  unfold Parisi.retentionSubsetSumStatement
  intro V _ _ f hf
  unfold Parisi.Local.distinguished
  exact Finset.measurable_fun_sum _ (fun s _ => subsetSum_term_measurable f hf s)

end Parisi.Retention.Proofs
