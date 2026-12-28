module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.AuxPath

public theorem auxPathJumpIntegrate : Parisi.auxPathJumpIntegrateStatement := by
  intro p d L x havg hbound

  have : IsProbabilityMeasure (realNoise d L) := by
    unfold realNoise iid
    infer_instance

  have hint : ∀ k ∈ Finset.range (depth d),
      Integrable (fun ω => jumpSq (profileEnergy p (torusK d L) ω) (site x) k)
        (realNoise d L) :=
    fun k hk => (havg k (Finset.mem_range.mp hk)).2.1

  have hsum : ∑ k ∈ Finset.range (depth d), pathMean p 1 (changeSq p x k) =
      ∑ k ∈ Finset.range (depth d),
        ∫ ω, jumpSq (profileEnergy p (torusK d L) ω) (site x) k ∂(realNoise d L) :=
    Finset.sum_congr rfl fun k hk => (havg k (Finset.mem_range.mp hk)).2.2

  have hsumint : Integrable
      (fun ω => ∑ k ∈ Finset.range (depth d),
        jumpSq (profileEnergy p (torusK d L) ω) (site x) k) (realNoise d L) :=
    integrable_finsetSum _ hint
  have hmono : ∫ ω, ∑ k ∈ Finset.range (depth d),
        jumpSq (profileEnergy p (torusK d L) ω) (site x) k ∂(realNoise d L) ≤
      ∫ _ω, (1 : ℝ) ∂(realNoise d L) :=
    integral_mono hsumint (integrable_const 1)
      fun ω => hbound (profileEnergy p (torusK d L) ω)
  rw [hsum, ← integral_finsetSum _ hint]
  calc _ ≤ ∫ _ω, (1 : ℝ) ∂(realNoise d L) := hmono
    _ = 1 := by simp

end Parisi.AuxPath.Proofs
