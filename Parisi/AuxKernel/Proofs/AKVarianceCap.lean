module
public import Parisi.AuxKernel.Statements.Moments

namespace Parisi.AuxKernel.Proofs

private lemma sqNorm_nonneg_aux {I : Type} [Fintype I] (x : I → ℝ) :
    0 ≤ Parisi.Local.sqNorm x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

private lemma sizeSq_nonneg_aux {d : Parisi.Dim} {L : Parisi.Side} (v : Parisi.Spatial.Vec d L) :
    0 ≤ Parisi.Spatial.sizeSq v :=
  Finset.sum_nonneg (fun x _ => sq_nonneg (v x))

public theorem AKVarianceCap : Parisi.AKVarianceCapStatement := by
  unfold Parisi.AKVarianceCapStatement
  intro p d L hδ K a A hA
  have hS : 0 ≤ Parisi.Local.sqNorm (Parisi.amplitudes p K) := sqNorm_nonneg_aux _
  have hsz : 0 ≤ Parisi.Spatial.sizeSq a := sizeSq_nonneg_aux a
  have hD : 0 ≤ (Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d :=
    mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hV : 0 ≤ (Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d *
      Parisi.Spatial.sizeSq a :=
    mul_nonneg hD hsz
  have hcap : (Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d *
      Parisi.Spatial.sizeSq a ≤ (Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d * A :=
    mul_le_mul_of_nonneg_left hA hD
  unfold Parisi.akVar Parisi.akV
  rw [NNReal.coe_add, Real.coe_toNNReal _ hS, Real.coe_toNNReal _ hV]
  linarith

end Parisi.AuxKernel.Proofs
