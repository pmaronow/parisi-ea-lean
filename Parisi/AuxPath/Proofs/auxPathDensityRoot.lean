module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial Parisi.AuxPath

public theorem auxPathDensityRoot : Parisi.auxPathDensityRootStatement := by
  unfold Parisi.auxPathDensityRootStatement
  intro p d L s z σ
  have hlev : levels d = depth d + 1 := rfl

  have hm : m d (depth d) = 1 / (levels d : ℝ) := by
    have h1 : (levels d : ℝ) - ((depth d : ℕ) : ℝ) = 1 := by
      rw [hlev]; push_cast; ring
    unfold m
    rw [h1]

  have hpos : ∀ k : ℕ, posAt (j := depth d) s (0 : Vec d L) (pathPart z) k =
      fun a => s * pathAt (pathPart z) k a := by
    intro k
    funext a
    simp only [posAt, pathAt, Pi.zero_apply, zero_add]
    ring

  have hzero : (fun a => s * pathAt (pathPart z) 0 a) = (0 : Vec d L) := by
    funext a
    simp [pathAt]

  have hspin : twist (fun _ => (1 : ℝ)) (fun a => s * pathAt (pathPart z) (depth d) a) σ
      = twist (fun _ => s) (pathAt (pathPart z) (depth d)) σ := by
    simp only [twist]
    exact Finset.sum_congr rfl fun x _ => by ring

  have h0 : levelFun p z s 0 (fun a => s * pathAt (pathPart z) 0 a) =
      backward (profileEnergy p (torusK d L) (noisePart z)) s (depth d) 0 := by
    unfold levelFun
    rw [Nat.sub_zero, hzero]

  have hsplit : ∑ k ∈ Finset.range (levels d),
      levelFun p z s k (fun a => s * pathAt (pathPart z) k a) =
      ∑ k ∈ Finset.range (depth d),
        backward (profileEnergy p (torusK d L) (noisePart z)) s (depth d - (k+1))
          (fun a => s * pathAt (pathPart z) (k+1) a) +
      backward (profileEnergy p (torusK d L) (noisePart z)) s (depth d) 0 := by
    rw [hlev, Finset.sum_range_succ', h0]
    rfl
  unfold logD
  simp only [endEnergy, hpos]
  simp only [pathLog]
  rw [hsplit, hspin, hm]
  ring

end Parisi.AuxPath.Proofs
