module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open MeasureTheory Parisi Parisi.AuxPath Parisi.Spatial

public theorem auxPathPairIntegrate : Parisi.auxPathPairIntegrateStatement := by
  intro p d L x y hAvg hId hExp
  unfold avgPairEq

  have hle : ∀ k ∈ Finset.range (Parisi.Spatial.levels d), k ≤ Parisi.Spatial.depth d := by
    intro k hk
    have hlt := Finset.mem_range.mp hk
    unfold Parisi.Spatial.levels at hlt
    omega

  have hint : ∀ k ∈ Finset.range (Parisi.Spatial.levels d),
      Integrable (fun ω => insertion (profileEnergy p (torusK d L) ω) (pair x y) k)
        (realNoise d L) :=
    fun k hk => (hAvg k (hle k hk)).2.1

  have hpt : ∀ ω, 1 - dTwo (profileEnergy p (torusK d L) ω) (pair x y) (Parisi.Spatial.depth d) 0 =
      (∑ k ∈ Finset.range (Parisi.Spatial.levels d),
        insertion (profileEnergy p (torusK d L) ω) (pair x y) k) / Parisi.Spatial.levels d :=
    fun ω => hId (profileEnergy p (torusK d L) ω)
  rw [hExp, integral_congr_ae (ae_of_all (realNoise d L) hpt), integral_div,
    integral_finsetSum _ hint]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  exact ((hAvg k (hle k hk)).2.2).symm

end Parisi.AuxPath.Proofs
