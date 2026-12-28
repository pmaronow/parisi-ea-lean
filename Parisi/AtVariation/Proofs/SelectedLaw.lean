module
public import Parisi.AtVariation.Statements.Law
public import Parisi.ParisiMinimum.Proofs.SelectedPair

namespace Parisi.AtVariation.Proofs
open MeasureTheory

private theorem continuous_pow_unitQ (j : ℕ) :
    Continuous (fun x : Parisi.UnitQ => x.val ^ j) :=
  (continuous_subtype_val).pow j

private theorem overlapMoment_eq_moment (ν : Parisi.OrderLaw) (j : ℕ) :
    SpinGlass.overlapMoment ν j = Parisi.moment ν j :=
  rfl

private theorem integrable_pow_unitQ (ν : Parisi.OrderLaw) (j : ℕ) :
    Integrable (fun x : Parisi.UnitQ => x.val ^ j) ν.toMeasure :=
  (continuous_pow_unitQ j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

public theorem SelectedLaw : Parisi.AtVariation.SelectedLawStatement := by
  unfold Parisi.AtVariation.SelectedLawStatement
  intro hRec hMin p
  refine ⟨Parisi.ParisiMinimum.Proofs.SelectedPair hRec hMin p, ?_⟩
  intro j
  exact ⟨(continuous_pow_unitQ j).measurable,
    integrable_pow_unitQ (Parisi.parisiMeasure p) j,
    overlapMoment_eq_moment (Parisi.parisiMeasure p) j⟩

end Parisi.AtVariation.Proofs
