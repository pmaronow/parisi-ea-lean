module
public import Parisi.Stability.Statements.Probe

namespace Parisi.Stability.Proofs

open MeasureTheory ProbabilityTheory

private lemma probe_sq_eq (F G : ℝ → ℝ) (x : ℝ) :
    Parisi.stabilityProbe F G x ^ 2 =
      Parisi.stabilityProbe F G x * deriv G x - Parisi.stabilityProbe F G x * deriv F x := by
  unfold Parisi.stabilityProbe
  ring

public theorem stabilitySquareIntegral : Parisi.stabilitySquareIntegralStatement := by
  intro p F G
  dsimp only
  intro hF hG
  have hfun : (fun x => Parisi.stabilityProbe F G x ^ 2) =
      fun x => Parisi.stabilityProbe F G x * deriv G x - Parisi.stabilityProbe F G x * deriv F x :=
    funext (probe_sq_eq F G)
  have hint : Integrable (fun x => Parisi.stabilityProbe F G x ^ 2)
      (gaussianReal 0 p.γ.toNNReal) := by
    rw [hfun]
    exact hG.sub' hF
  refine ⟨hint, ?_⟩
  unfold Parisi.Local.atField
  rw [hfun]
  exact integral_sub hG hF

end Parisi.Stability.Proofs
