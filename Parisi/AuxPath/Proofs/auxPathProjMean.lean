module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory

public theorem auxPathProjMean : Parisi.auxPathProjMeanStatement := by
  unfold Parisi.auxPathProjMeanStatement
  intro p d L Q hW hT hI i y y'
  unfold Parisi.auxPathProjWeighted at hW
  unfold Parisi.auxPathProjTranslated at hT
  obtain ⟨T, hTpres, hTlog, hTpart⟩ := hT (y' - y)
  have hy : y + (y' - y) = y' := by abel
  have hwT : ∀ z : Parisi.Spatial.Inputs d L → ℝ,
      Parisi.auxPathProjWeight p (T z) = Parisi.auxPathProjWeight p z := by
    intro z
    unfold Parisi.auxPathProjWeight
    rw [hTlog z]
  have hF : ∀ w, Integrable (fun z => Parisi.Spatial.pathPart z i w) Q.toMeasure :=
    fun w => hI (Sum.inr (i, w))
  have hWy := hW (fun z => Parisi.Spatial.pathPart z i y) (hF y)
  have hWy' := hW (fun z => Parisi.Spatial.pathPart z i y') (hF y')
  have key :
      (∫ z, Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y'
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure) =
        ∫ z, Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := by
    have h2 := hTpres.2.integral_comp hTpres.1
      (fun z => Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y)
    calc (∫ z, Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y'
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure)
        = ∫ x, (fun z => Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y)
            (T x) ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := by
          congr 1
          funext x
          dsimp only
          rw [hwT x, hTpart x i y, hy]
      _ = ∫ z, Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y
            ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := h2
  calc (∫ z, Parisi.Spatial.pathPart z i y ∂Q.toMeasure)
      = ∫ z, Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := hWy.2.symm
    _ = ∫ z, Parisi.auxPathProjWeight p z * Parisi.Spatial.pathPart z i y'
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := key.symm
    _ = ∫ z, Parisi.Spatial.pathPart z i y' ∂Q.toMeasure := hWy'.2

end Parisi.AuxPath.Proofs
