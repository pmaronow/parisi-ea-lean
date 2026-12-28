module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.Local

variable {d : Dim} {L : Side}

private def spinShift (a : Torus d L) : Equiv.Perm (Spin (Torus d L)) where
  toFun τ := fun y => τ (y + a)
  invFun τ := fun y => τ (y - a)
  left_inv τ := by
    funext y
    simp
  right_inv τ := by
    funext y
    simp

private theorem spinShift_apply (a : Torus d L) (τ : Spin (Torus d L)) (y : Torus d L) :
    spinShift a τ y = τ (y + a) := rfl

private theorem spinShift_allPlus (a : Torus d L) : spinShift a (allPlus _) = allPlus _ := rfl

private def inputShift (π : Equiv.Perm (Features (Torus d L))) (a : Torus d L) :
    Equiv.Perm (Parisi.Spatial.Inputs d L) :=
  Equiv.sumCongr π (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight a))

private theorem noisePart_comp (π : Equiv.Perm (Features (Torus d L))) (a : Torus d L)
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    noisePart (z ∘ inputShift π a) = noisePart z ∘ π := rfl

private theorem pathPart_comp (π : Equiv.Perm (Features (Torus d L))) (a : Torus d L)
    (z : Parisi.Spatial.Inputs d L → ℝ) (i : Fin (depth d)) (y : Torus d L) :
    pathPart (z ∘ inputShift π a) i y = pathPart z i (y + a) := rfl

private theorem twist_spinShift (a : Torus d L) (x : Torus d L → ℝ) (τ : Spin (Torus d L)) :
    Parisi.Spatial.twist (fun _ => 1) (Parisi.auxPathProjShift a x) (spinShift a τ) =
      Parisi.Spatial.twist (fun _ => 1) x τ := by
  unfold Parisi.Spatial.twist Parisi.auxPathProjShift
  simp only [spinShift_apply, one_mul]
  exact Equiv.sum_comp (Equiv.addRight a) (fun w => x w * sign (τ w))

public theorem auxPathProjShiftAction : Parisi.auxPathProjShiftActionStatement := by
  intro d L a hA π hπ
  refine ⟨inputShift π a, spinShift a, spinShift_allPlus a, ?_, fun z i y => pathPart_comp π a z i y⟩
  unfold Parisi.auxPathProjAction
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · intro x y c
    funext w
    simp [Parisi.auxPathProjShift]
  · intro x τ
    exact twist_spinShift a x τ
  · intro p z τ
    show profileEnergy p (torusK d L) (noisePart (z ∘ inputShift π a)) (spinShift a τ) =
      profileEnergy p (torusK d L) (noisePart z) τ
    rw [noisePart_comp]
    exact hπ p (noisePart z) τ
  · intro z k
    show Parisi.Spatial.pathAt (Parisi.Spatial.pathPart (z ∘ inputShift π a)) k =
      Parisi.auxPathProjShift a (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k)
    funext x
    simp only [Parisi.Spatial.pathAt, pathPart_comp, Parisi.auxPathProjShift]

end Parisi.AuxPath.Proofs
