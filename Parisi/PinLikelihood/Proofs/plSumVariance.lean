module
public import Parisi.PinLikelihood.Statements.Rows

namespace Parisi.PinLikelihood.Proofs

private theorem plV_le_fullSum (p : Parameters) {d : Dim} {L : Side}
    (B : Finset (Torus d L)) (y : Torus d L)
    (hK : ∀ x y, 0 ≤ torusK d L x y) :
    plV p B y ≤ ∑ x ∈ B, p.t * torusK d L x y := by
  unfold plV Parisi.Spatial.tiltVar
  split_ifs with h
  · exact Finset.sum_nonneg fun x _ => mul_nonneg p.ht.le (hK x y)
  · exact le_rfl

public theorem plSumVariance : Parisi.plSumVarianceStatement := by
  unfold Parisi.plSumVarianceStatement
  intro hprof p d L B
  have hK := hprof d L
  obtain ⟨hV, hrow⟩ := hK
  have hnn : ∀ x y, 0 ≤ torusK d L x y := hV.2.1
  calc ∑ y, plV p B y
      ≤ ∑ y, ∑ x ∈ B, p.t * torusK d L x y :=
        Finset.sum_le_sum fun y _ => plV_le_fullSum p B y hnn
    _ = ∑ x ∈ B, ∑ y, p.t * torusK d L x y := Finset.sum_comm
    _ = ∑ x ∈ B, p.t * ∑ y, torusK d L x y := by
        simp only [Finset.mul_sum]
    _ = ∑ x ∈ B, p.t := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hrow x, mul_one]
    _ = p.t * B.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Parisi.PinLikelihood.Proofs
