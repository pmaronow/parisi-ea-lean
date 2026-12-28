module
public import Parisi.AuxPath.Statements.Levels

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial

private theorem vec_eq_sum {d : Dim} {L : Side} (v : Vec d L) :
    v = ∑ x, v x • (Pi.single x (1 : ℝ) : Vec d L) := by
  funext z
  simp [Finset.sum_apply, Pi.single_apply]

private theorem bilin_expand {d : Dim} {L : Side}
    (B : Vec d L →L[ℝ] Vec d L →L[ℝ] ℝ) (v w : Vec d L) :
    B v w = ∑ x, ∑ y, v x * w y * B (Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ)) := by
  calc B v w
      = B (∑ x, v x • (Pi.single x (1 : ℝ) : Vec d L))
          (∑ y, w y • (Pi.single y (1 : ℝ) : Vec d L)) := by
        rw [← vec_eq_sum v, ← vec_eq_sum w]
    _ = ∑ x, ∑ y, v x * w y * B (Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ)) := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

public theorem auxPathBasis : Parisi.auxPathBasisStatement := by
  unfold Parisi.auxPathBasisStatement
  intro d L A v
  have h1 : ip v (act (fun x y => A (Pi.single y (1 : ℝ)) (Pi.single x (1 : ℝ))) v)
      = ∑ x, ∑ y, v x * v y * A (Pi.single y (1 : ℝ)) (Pi.single x (1 : ℝ)) := by
    simp only [ip, act, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1, bilin_expand A v v]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Parisi.AuxPath.Proofs
