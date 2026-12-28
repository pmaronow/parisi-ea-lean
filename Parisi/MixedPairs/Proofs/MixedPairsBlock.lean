module
public import Parisi.MixedPairs.Statements.Conclusion

namespace Parisi.MixedPairs.Proofs

open Parisi Parisi.Main

private def pairFun (i j : Fin 4) : C(Block 1 4, ℝ) :=
  ⟨fun M => (M 0 1).val * (M i j).val, by
    exact Continuous.mul (continuous_subtype_val.comp (continuous_apply_apply 0 1))
      (continuous_subtype_val.comp (continuous_apply_apply i j))⟩

private theorem labels_lt (c : Parisi.Main.Pattern) :
    c.labels.1 < 4 ∧ c.labels.2 < 4 := by
  cases c <;> decide

public theorem MixedPairsBlock : Parisi.MixedPairsBlockStatement := by
  intro c
  obtain ⟨h1, h2⟩ := labels_lt c
  refine ⟨pairFun ⟨c.labels.1, h1⟩ ⟨c.labels.2, h2⟩, ?_⟩
  intro R
  rfl

end Parisi.MixedPairs.Proofs
