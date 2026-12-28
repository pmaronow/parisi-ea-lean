module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

private lemma sgWM_sum_eq (d : Dim) (L : Side) (k : ℕ) :
    (∑ f ∈ sgWords d L k, |sgCoeff f|) =
      (∑ z ∈ sgNeighbors d L, |sgWeight z|) ^ k := by
  calc (∑ f ∈ sgWords d L k, |sgCoeff f|)
      = ∑ f ∈ sgWords d L k, ∏ i, |sgWeight (f i)| := by
        apply Finset.sum_congr rfl
        intro f _
        unfold sgCoeff
        rw [Finset.abs_prod]
    _ = ∏ _i : Fin k, ∑ z ∈ sgNeighbors d L, |sgWeight z| := by
        unfold sgWords
        exact (Finset.prod_univ_sum (fun _ : Fin k => sgNeighbors d L)
          (fun _ z => |sgWeight z|)).symm
    _ = (∑ z ∈ sgNeighbors d L, |sgWeight z|) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sgWM_nonneg (d : Dim) (L : Side) :
    0 ≤ ∑ z ∈ sgNeighbors d L, |sgWeight z| :=
  Finset.sum_nonneg (fun z _ => abs_nonneg (sgWeight z))

public theorem sgWordMass : Parisi.sgWordMassStatement := by
  intro d L k h
  rw [sgWM_sum_eq d L k]
  exact pow_le_pow_left₀ (sgWM_nonneg d L) h k

end Parisi.StarGeometry.Proofs
