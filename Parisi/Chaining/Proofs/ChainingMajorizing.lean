module
public import Parisi.Chaining.Statements.Atlas
import Parisi.Vendor.Atlas.MathlibExt.Probability.MajorizingMeasure

namespace Parisi.Chaining.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public theorem ChainingMajorizing : Parisi.ChainingMajorizingStatement := by
  obtain ⟨L, hL, hmm⟩ := MathlibExt.Probability.MajorizingMeasureWanted.majorizing_measure.{0, 0}
  refine ⟨L, hL, ?_⟩
  intro J I _ _ _ _ a hmeas _ hcen hvmeas hgauss hedist
  have hc : (edist : I → I → ℝ≥0∞) =
      MathlibExt.Probability.GenericChaining.canonicalDist (Parisi.iid J).toMeasure
        (fun i => Parisi.Local.lin (a i)) := hedist
  have key := hmm (J → ℝ) (Parisi.iid J).toMeasure I (fun i => Parisi.Local.lin (a i))
    hmeas hgauss hcen
  rw [hc]
  exact key.1

end Parisi.Chaining.Proofs
