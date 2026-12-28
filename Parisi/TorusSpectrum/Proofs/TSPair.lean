module
public import Parisi.TorusSpectrum.Statements.Symbols

namespace Parisi.TorusSpectrum.Proofs

open Parisi
open Parisi.Spatial
open scoped ComplexConjugate

private theorem highModes_neg_mem {d : Dim} {L : Side} (hev : ∀ k : Torus d L, lam (-k) = lam k)
    (k : Torus d L) : -k ∈ highModes d L ↔ k ∈ highModes d L := by
  simp only [highModes, Finset.mem_filter, Finset.mem_univ, true_and, hev k]

private theorem wave_conj_neg {d : Dim} {L : Side} (waves : TSWaveStatement)
    (k z : Torus d L) : starRingEnd ℂ (wave k z) = wave (-k) z :=
  ((waves d L k).2.2.1 z).symm

public theorem TSPair : Parisi.TSPairStatement := by
  unfold Parisi.TSPairStatement
  intro waves hev d L z
  rw [map_sum]
  calc ∑ k ∈ highModes d L, starRingEnd ℂ (wave k z)
      = ∑ k ∈ highModes d L, wave (-k) z :=
        Finset.sum_congr rfl fun k _ => wave_conj_neg waves k z
    _ = ∑ k ∈ highModes d L, wave k z :=
        Finset.sum_equiv (Equiv.neg (Torus d L))
          (fun k => by
            rw [Equiv.neg_apply]
            exact (highModes_neg_mem (hev d L) k).symm)
          (fun k _ => by rw [Equiv.neg_apply])

end Parisi.TorusSpectrum.Proofs
