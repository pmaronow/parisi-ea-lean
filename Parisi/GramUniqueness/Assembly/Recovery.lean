module
public import Parisi.GramUniqueness.Statements.Recovery

public section
open MeasureTheory

namespace Parisi.GramUniqueness

theorem measurable_signed_block (n : ℕ) : Measurable (block (C := 1) n) := by
  unfold block
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply j.val).comp (measurable_pi_apply i.val)

theorem blocksDetermine_of_finiteLaws (factor : CoordinateFactorStatement)
    (determine : FiniteLawsDetermineStatement) : BlocksDetermineStatement := by
  intro P Q h
  apply determine P Q
  intro s
  obtain ⟨n, π, hπ, hs⟩ := factor s
  rw [hs, ← Measure.map_map hπ (measurable_signed_block n), h n,
    Measure.map_map hπ (measurable_signed_block n)]

end Parisi.GramUniqueness
