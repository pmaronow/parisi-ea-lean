module
public import Parisi.AuxPath.Statements.Levels

open scoped ContDiff
namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial

private theorem site_eq_direction_single {d : Dim} {L : Side} (i : Torus d L) :
    site i = direction (Pi.single i (1 : ℝ)) := by
  funext σ
  simp [site, direction, Pi.single_apply]

private theorem perturb_pair_eq {d : Dim} {L : Side} (H : Cube d L → ℝ) (i l : Torus d L)
    (k : ℕ) (z : Inputs d L → ℝ) :
    (fun h : ℝ => backward (fun σ => H σ + h * sign (σ i) * sign (σ l)) 1 (depth d - k)
        (pathAt (pathPart z) k))
      = (fun t : ℝ => backward (fun σ => H σ + t * pair i l σ) 1 (depth d - k)
        (pathAt (pathPart z) k)) := by
  funext h
  congr 1
  funext σ
  simp only [pair, site, mul_assoc]

public theorem auxPathLevelIDs : Parisi.auxPathLevelIDsStatement := by
  unfold Parisi.auxPathLevelIDsStatement Parisi.AuxPath.levelIDs
  intro hMove hLine hBasis p d L hsm k hk z
  dsimp only
  set H : Cube d L → ℝ := profileEnergy p (torusK d L) (noisePart z) with hH
  have hf : ContDiff ℝ ∞ (levelFun p z 1 k) := hsm k hk z

  have hL1 : ∀ v : Vec d L,
      deriv (fun t : ℝ => levelFun p z 1 k (pathAt (pathPart z) k + t • v)) 0
        = fderiv ℝ (levelFun p z 1 k) (pathAt (pathPart z) k) v :=
    fun v => (hLine d L (levelFun p z 1 k) hf (pathAt (pathPart z) k) v).1
  have hL2 : ∀ v : Vec d L,
      deriv (deriv (fun t : ℝ => levelFun p z 1 k (pathAt (pathPart z) k + t • v))) 0
        = fderiv ℝ (fderiv ℝ (levelFun p z 1 k)) (pathAt (pathPart z) k) v v :=
    fun v => (hLine d L (levelFun p z 1 k) hf (pathAt (pathPart z) k) v).2
  refine ⟨fun i => ?_, fun i l => ?_, fun v => ?_⟩
  ·
    show levelGradient p z k i = dOne H (site i) (depth d - k) (pathAt (pathPart z) k)
    rw [site_eq_direction_single i, dOne,
      hMove d L H (Pi.single i (1 : ℝ)) (depth d - k) (pathAt (pathPart z) k)]
    exact (hL1 (Pi.single i (1 : ℝ))).symm
  ·
    show deriv (fun h : ℝ => backward (fun σ => H σ + h * sign (σ i) * sign (σ l)) 1
        (depth d - k) (pathAt (pathPart z) k)) 0
      = dOne H (pair i l) (depth d - k) (pathAt (pathPart z) k)
    rw [dOne]
    exact congrArg (fun F : ℝ → ℝ => deriv F 0) (perturb_pair_eq H i l k z)
  ·
    show ip v (act (levelHessian p z k) v)
      = dTwo H (direction v) (depth d - k) (pathAt (pathPart z) k)
    rw [dTwo, hMove d L H v (depth d - k) (pathAt (pathPart z) k)]
    have hc : deriv (deriv (fun t : ℝ => backward H 1 (depth d - k)
        (pathAt (pathPart z) k + t • v))) 0
        = fderiv ℝ (fderiv ℝ (levelFun p z 1 k)) (pathAt (pathPart z) k) v v := hL2 v
    rw [hc]
    exact hBasis d L (fderiv ℝ (fderiv ℝ (levelFun p z 1 k)) (pathAt (pathPart z) k)) v

end Parisi.AuxPath.Proofs
