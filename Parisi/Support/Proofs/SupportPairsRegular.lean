module
public import Parisi.Support.Statements.Recurrence

namespace Parisi.Support.Proofs

open MeasureTheory

private theorem supportPairs_continuous (f : C(Parisi.Signed, ℝ)) (n : ℕ) :
    Continuous (Parisi.supportPairs f n) := by
  unfold Parisi.supportPairs
  refine continuous_finsetProd _ fun j _ => ?_
  exact continuous_const.sub
    (f.continuous.comp ((continuous_apply (2 * j.val + 1)).comp (continuous_apply (2 * j.val))))

private theorem supportPairs_integrable (f : C(Parisi.Signed, ℝ)) (n : ℕ)
    (Λ : Parisi.Law Parisi.Arr) :
    Integrable (Parisi.supportPairs f n) Λ.toMeasure :=
  (supportPairs_continuous f n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

public theorem SupportPairsRegular : Parisi.SupportPairsRegularStatement := by
  unfold Parisi.SupportPairsRegularStatement
  intro f n
  exact ⟨supportPairs_continuous f n, fun Λ => supportPairs_integrable f n Λ⟩

end Parisi.Support.Proofs

namespace Parisi

public theorem SupportPairsRegular : Parisi.SupportPairsRegularStatement :=
  Parisi.Support.Proofs.SupportPairsRegular

end Parisi
