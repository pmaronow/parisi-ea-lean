module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

private lemma sq_le_of_sq_le_mul {z a : ℝ} (h : z ^ 2 ≤ a ^ 2 * z) :
    z ≤ a ^ 2 := by
  by_contra hlt
  have hlt' : a ^ 2 < z := not_le.mp hlt
  have hpos : 0 < z := lt_of_le_of_lt (sq_nonneg a) hlt'
  have h2 : a ^ 2 * z < z * z := mul_lt_mul_of_pos_right hlt' hpos
  nlinarith

public theorem csOpRow : Parisi.csOpRowStatement := by
  intro d L M a hM
  unfold Parisi.Spatial.OpBound at hM
  obtain ⟨ha, hop⟩ := hM
  unfold Parisi.Spatial.RowBound
  refine ⟨ha, fun x => ?_⟩
  have key := hop (M x)
  have hrow : Parisi.Spatial.act M (M x) x = Parisi.Spatial.sizeSq (M x) := by
    unfold Parisi.Spatial.act Parisi.Spatial.sizeSq
    exact Finset.sum_congr rfl fun y _ => by ring
  have hle : (Parisi.Spatial.act M (M x) x) ^ 2
      ≤ Parisi.Spatial.sizeSq (Parisi.Spatial.act M (M x)) := by
    unfold Parisi.Spatial.sizeSq
    exact Finset.single_le_sum (f := fun y => (Parisi.Spatial.act M (M x) y) ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ x)
  have h1 : (Parisi.Spatial.sizeSq (M x)) ^ 2
      ≤ a ^ 2 * Parisi.Spatial.sizeSq (M x) := by
    calc (Parisi.Spatial.sizeSq (M x)) ^ 2
        = (Parisi.Spatial.act M (M x) x) ^ 2 := by rw [hrow]
      _ ≤ Parisi.Spatial.sizeSq (Parisi.Spatial.act M (M x)) := hle
      _ ≤ a ^ 2 * Parisi.Spatial.sizeSq (M x) := key
  exact sq_le_of_sq_le_mul h1

end Parisi.ColumnSwap.Proofs
