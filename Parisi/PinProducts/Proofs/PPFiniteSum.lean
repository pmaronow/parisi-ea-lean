module
public import Parisi.PinProducts.Statements.Integration

namespace Parisi.PinProducts.Proofs

public theorem PPFiniteSum : Parisi.PPFiniteSumStatement := by
  intro X I _ μ s f a F hF hf
  have hint : ∀ l ∈ s, MeasureTheory.Integrable (f l) μ := fun l hl => (hf l hl).1
  have hsum : ∑ l ∈ s, (∫ x, f l x ∂μ) = ∑ l ∈ s, a l :=
    Finset.sum_congr rfl fun l hl => (hf l hl).2
  have hFeq : F = fun x => ∑ l ∈ s, f l x := funext hF
  have hI : MeasureTheory.Integrable F μ := by
    rw [hFeq]
    exact MeasureTheory.integrable_finsetSum s hint
  have key : ∫ x, F x ∂μ = ∑ l ∈ s, a l := by
    rw [hFeq]
    exact (MeasureTheory.integral_finsetSum s hint).trans hsum
  show MeasureTheory.Integrable F μ ∧ ∫ x, F x ∂μ = ∑ l ∈ s, a l
  exact ⟨hI, key⟩

end Parisi.PinProducts.Proofs
