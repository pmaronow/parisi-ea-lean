module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

public theorem PCLow : Parisi.PCLowStatement := by
  intro hC hF p d L B F W hFb hW i q y

  have hterm : ∀ β : B → ℕ,
      Integrable (fun e => Parisi.PC.wc p i B F W β e *
        Parisi.PC.mono β (Parisi.PC.field p B e)) (Parisi.Spatial.ambient d L) ∧
      (∫ e, Parisi.PC.wc p i B F W β e * Parisi.PC.mono β (Parisi.PC.field p B e)
          ∂(Parisi.Spatial.ambient d L)) =
        Parisi.PC.mgf p β * Parisi.PC.coeffMean p i B F W β := by
    intro β
    obtain ⟨hreg, hint⟩ := hC p d L B F W hFb hW i β
    exact hF p d L B (Parisi.PC.wc p i B F W β) hreg hint β
  unfold Parisi.PC.low Parisi.PC.poly
  constructor
  ·
    refine integrable_finsetSum _ ?_
    intro β _
    exact (hterm β).1.const_mul _
  ·
    rw [integral_finsetSum _ ?_]
    · refine Finset.sum_congr rfl ?_
      intro β _
      rw [integral_const_mul, (hterm β).2]
      ring
    · intro β _
      exact (hterm β).1.const_mul _

end Parisi.PinCoefficients.Proofs
