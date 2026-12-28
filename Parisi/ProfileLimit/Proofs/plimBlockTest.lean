module
public import Parisi.ProfileLimit.Statements.Arrays

namespace Parisi.ProfileLimit.Proofs

open MeasureTheory

private theorem continuous_block_overlaps {C : ℝ} (n : ℕ) :
    Continuous (fun R : Parisi.Overlaps C => Parisi.block n R) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply j.val).comp (continuous_apply i.val)

private theorem continuous_test_block {C : ℝ} (n : ℕ) (F : C(Parisi.Block C n, ℝ)) :
    Continuous (fun R : Parisi.Overlaps C => F (Parisi.block n R)) :=
  F.continuous.comp (continuous_block_overlaps n)

public theorem plimBlockTest : Parisi.plimBlockTestStatement := by
  intro C n F
  have hc : Continuous (fun R : Parisi.Overlaps C => F (Parisi.block n R)) :=
    continuous_test_block n F
  refine ⟨hc, fun P => ?_⟩
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Parisi.ProfileLimit.Proofs
