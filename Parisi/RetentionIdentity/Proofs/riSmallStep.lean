module
public import Parisi.RetentionIdentity.Statements.Endpoints

namespace Parisi.RetentionIdentity.Proofs

public theorem riSmallStep : Parisi.riSmallStepStatement := by
  unfold Parisi.riSmallStepStatement Parisi.riSmallStatement Parisi.riValidStatement
    Parisi.riScaledMeanStatement Parisi.riDominationStatement
    Parisi.riPressureBoundsStatement
  intro hvalid hscaled hdom hpb p V _ _ _ K hK a ha
  have ha0 : 0 < a := ha.1
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsc := hscaled p V K a ha0
  have hbound : ∀ s : Finset V, s.Nonempty →
      |Parisi.pressure p (Parisi.Local.retained K a s)| ≤
        Real.log 2 + p.γ / 2 +
          p.t / 4 * Parisi.mean (Parisi.Local.row (Parisi.Local.retained K a s)) := by
    intro s hs
    have : Nonempty s := hs.to_subtype
    obtain ⟨h1, h2⟩ := hpb p s (Parisi.Local.retained K a s) (hvalid V K hK a ha0 s)
    rw [abs_of_nonneg (le_trans hlog h1)]
    exact h2
  have hdomain := hdom V K hK a ha
    (fun s => Parisi.pressure p (Parisi.Local.retained K a s))
    (Real.log 2 + p.γ / 2) (p.t / 4) hbound
  rw [hsc, abs_mul, abs_of_pos ha0]
  exact mul_le_mul_of_nonneg_left hdomain ha0.le

end Parisi.RetentionIdentity.Proofs
