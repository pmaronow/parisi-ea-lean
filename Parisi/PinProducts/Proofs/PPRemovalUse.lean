module
public import Parisi.PinProducts.Statements.Finish

namespace Parisi.PinProducts.Proofs

public theorem PPRemovalUse : Parisi.PPRemovalUseStatement := by
  intro p d L H B k F hrem hmeas hfirst henv

  have hamp : Spatial.amp d L .original B = Spatial.amp d L .original ∅ := by
    funext x
    simp [Spatial.amp]

  have hint : MeasureTheory.Integrable (Spatial.envelope (k+1) (fun _ => F))
      (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure := by
    rw [henv]
    exact MeasureTheory.integrable_const 1
  have hval : ∫ z, Spatial.envelope (k+1) (fun _ => F) z
      ∂(Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure = 1 := by
    rw [henv]
    simp [MeasureTheory.integral_const]
  refine ⟨?_, ?_⟩
  · unfold Spatial.expect Spatial.samples
    rw [hamp]
  · have hbound := hrem B (k+1) (by omega) (fun _ => F) hmeas (fun _ => hfirst) hint B
      (Or.inr rfl)
    rw [hval, mul_one] at hbound
    have hexp : Spatial.expect p .auxiliary B F =
        Spatial.samples p .auxiliary B ∅ (fun _ => F) := rfl
    rw [hexp]
    exact hbound

end Parisi.PinProducts.Proofs
