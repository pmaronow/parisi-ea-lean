module
public import Parisi.Support.Statements.Atom

namespace Parisi.Support.Proofs

open MeasureTheory

private theorem supportEval_integrable (f : C(Parisi.Signed, ℝ)) (G : Parisi.Law Parisi.Signed) :
    Integrable (fun x => f x) G.toMeasure :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public theorem SupportEvalBounds : Parisi.SupportEvalBoundsStatement := by
  intro f hf G
  have hint : Integrable (fun x => f x) G.toMeasure := supportEval_integrable f G
  refine ⟨hint, ?_, ?_⟩
  · unfold Parisi.supportValue
    exact integral_nonneg fun x => (hf x).1
  · unfold Parisi.supportValue
    have h1 : ∫ _x, (1 : ℝ) ∂G.toMeasure = 1 := by
      simp
    calc ∫ x, f x ∂G.toMeasure ≤ ∫ _x, (1 : ℝ) ∂G.toMeasure :=
          integral_mono hint (integrable_const 1) fun x => (hf x).2
      _ = 1 := h1

end Parisi.Support.Proofs

public theorem Parisi.SupportEvalBounds : Parisi.SupportEvalBoundsStatement :=
  Parisi.Support.Proofs.SupportEvalBounds
