module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma integral_lipschitz_arr {E : Type} [RCLike E] (P : Law Arr) :
    LipschitzWith 1 (fun g : C(Arr, E) => ∫ R, g R ∂P.toMeasure) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  have hi : ∀ h : C(Arr, E), Integrable (fun R => h R) P.toMeasure := fun h =>
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ‖(∫ R, f R ∂P.toMeasure) - ∫ R, g R ∂P.toMeasure‖ ≤ ‖f - g‖ := by
    rw [← integral_sub (hi f) (hi g)]
    have hb : ∀ᵐ R ∂P.toMeasure, ‖(f - g) R‖ ≤ ‖f - g‖ :=
      Filter.Eventually.of_forall fun R => ContinuousMap.norm_coe_le_norm (f - g) R
    exact (norm_integral_le_of_norm_le_const (C := ‖f - g‖) hb).trans (by simp)
  simpa [dist_eq_norm] using key

public theorem TypicalParamIntegral : Parisi.TypicalParamIntegralStatement := by
  intro Y _ E _ P F hF
  let G : C(Y, C(Arr, E)) := ContinuousMap.curry ⟨Function.uncurry F, hF⟩
  have hG : Continuous G := G.continuous
  have hfun : (fun y => ∫ R, F y R ∂P.toMeasure) =
      (fun g : C(Arr, E) => ∫ R, g R ∂P.toMeasure) ∘ G := by
    funext y
    rfl
  rw [hfun]
  exact (integral_lipschitz_arr P).continuous.comp hG

end Parisi.Typical.Proofs
