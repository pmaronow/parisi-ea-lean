module

public import Parisi.Brascamp.Statements.Energy

public section
namespace Parisi
open Local SpinGlass.Internal

theorem blGradNorm_of_coord (h : blCoordStatement) : blGradNormStatement := by
  intro I _ _ n e f hf y
  unfold sqNorm energyGrad
  simp_rw [h I n e f hf y]
  exact e.sum_comp (fun i => (fderiv ℝ f (blCoords e y) (Pi.single i 1)) ^ 2)

theorem blPointwise_of_coordinates
    (h₁ : blCoordStatement) (h₂ : blSecondStatement)
    (hform : blFormStatement) (hpos : blPositiveStatement)
    (hinv : blInverseStatement) (hcont : blContinuousStatement) :
    blPointwiseStatement := by
  intro I _ _ n e U f c hc hU hcurv hf
  have hess := h₂ I n e U hU (h₁ I n e U hU)
  have hH (y : Fin n → ℝ) :=
    hpos I n e U c (blCoords e y) _ hc hU (hcurv _) (hess y)
      (hform I n e (fderiv ℝ (fderiv ℝ U) (blCoords e y)) _ (hess y))
  have hPD := fun y => (hH y).1
  refine ⟨hPD, hcont I n e U f hU hf (h₁ I n e f hf) hess hPD, ?_⟩
  intro y
  rw [← blGradNorm_of_coord h₁ I n e f hf y]
  exact hinv n _ c hc (hPD y) (hH y).2 _

end Parisi
