module
public import Parisi.Factor.Statements.Transfer

namespace Parisi.Factor.Proofs

open MeasureTheory

public theorem faFixedField : Parisi.faFixedFieldStatement := by
  unfold Parisi.faFixedFieldStatement
  intro V _ _ G g hB
  obtain ⟨B, hB⟩ := hB
  have hg : Measurable g := measurable_of_finite g
  have hm : Measurable (fun σ : ℕ → Parisi.Spin V => g (σ 0)) :=
    hg.comp (measurable_pi_apply 0)
  exact (integrable_const B).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ => hB (σ 0))

end Parisi.Factor.Proofs
