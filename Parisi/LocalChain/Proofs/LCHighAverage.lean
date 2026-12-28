module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem normSq_translate {d : Dim} {L : Side} (p : Parameters) (i : System)
    (F : Field d L) (b : Torus d L) :
    normSq p i (fun σ x => F σ (x + b)) = normSq p i F := by
  unfold normSq mean
  congr 1
  exact Equiv.sum_comp (Equiv.addRight b) (fun y => expect p i ∅ fun σ => F σ y ^ 2)

private theorem lengthSq_nonneg' {d : Dim} {L : Side} (x : Torus d L) : 0 ≤ lengthSq x := by
  unfold lengthSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

public theorem LCHighAverage : Parisi.LCHighAverageStatement := by
  unfold LCHighAverageStatement
  intro d L p i S h
  have hshift : normSq p i S.field = normSq p i (highField S.s S.a S.a') :=
    normSq_translate p i (highField S.s S.a S.a') S.b
  have hlen : 0 ≤ lengthSq S.s := lengthSq_nonneg' S.s
  unfold rms
  rw [hshift]
  calc Real.sqrt (normSq p i (highField S.s S.a S.a'))
      ≤ Real.sqrt (lengthSq S.s * g p d L i) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (lengthSq S.s) * Real.sqrt (g p d L i) := Real.sqrt_mul hlen _

end Parisi.LocalChain.Proofs
