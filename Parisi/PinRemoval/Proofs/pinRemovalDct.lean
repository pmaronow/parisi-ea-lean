module
public import Parisi.PinRemoval.Statements.Limit
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable

namespace Parisi.PinRemoval.Proofs

open MeasureTheory Filter Topology

public theorem pinRemovalDct : Parisi.pinRemovalDctStatement := by
  intro A X _ _ μ g h M hg hM hbd hlim
  have hmeas : AEStronglyMeasurable h μ :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset A))
      (fun S => (hg S).aestronglyMeasurable) hlim
  have hbd_h : ∀ᵐ x ∂μ, ‖h x‖ ≤ M x := by
    filter_upwards [hlim] with x hx
    rw [Real.norm_eq_abs]
    have habs : Tendsto (fun S => |g S x|) atTop (𝓝 |h x|) :=
      (continuous_abs.tendsto (h x)).comp hx
    exact le_of_tendsto' habs (fun S => hbd S x)
  have hint : Integrable h μ := hM.mono' hmeas hbd_h
  refine ⟨hint, ?_⟩
  have hb : ∀ S, ∀ᵐ x ∂μ, ‖g S x‖ ≤ M x := fun S =>
    ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hbd S x
  exact tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall fun S => (hg S).aestronglyMeasurable)
    (Eventually.of_forall hb) hM hlim

end Parisi.PinRemoval.Proofs
