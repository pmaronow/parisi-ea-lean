module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

public theorem StIpBound : Parisi.StIpBoundStatement := by
  intro p d L s hprob hreg F hF hmeas
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, |F x| ≤ C := hF
  refine Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable ?_
  filter_upwards [hreg] with e he
  obtain ⟨_, hP, _⟩ := he

  have hbound : ∀ᵐ q ∂(Parisi.ST.Ip.stGibbs p s e),
      ‖F (Parisi.ST.Ip.readData e q)‖ ≤ C :=
    ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]
      exact hC _
  have key := norm_integral_le_of_norm_le_const hbound
  rw [probReal_univ, mul_one] at key
  exact key

end Parisi.SingleTransfer.Proofs
