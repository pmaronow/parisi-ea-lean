module
public import Parisi.Geometry.Statements.Paths

namespace Parisi.Geometry.Proofs

private theorem geoSum_split_at (d : Dim) {R : Type} (c : R → R → ℕ) (x y : Axis d → R)
    (i : Axis d) :
    Parisi.geoSum d c x y = c (x i) (y i) + ∑ j ∈ Finset.univ.erase i, c (x j) (y j) := by
  unfold Parisi.geoSum
  rw [Finset.add_sum_erase Finset.univ (fun j => c (x j) (y j)) (Finset.mem_univ i)]

private theorem geoSum_update_split_at (d : Dim) {R : Type} (c : R → R → ℕ)
    (x y : Axis d → R) (i : Axis d) (a : R) :
    Parisi.geoSum d c (Function.update x i a) y
      = c a (y i) + ∑ j ∈ Finset.univ.erase i, c (x j) (y j) := by
  unfold Parisi.geoSum
  rw [← Finset.add_sum_erase Finset.univ (fun j => c (Function.update x i a j) (y j))
    (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

public theorem GeoUpdateRemaining : Parisi.GeoUpdateRemainingStatement := by
  intro d R c x y i a h
  rw [geoSum_update_split_at, geoSum_split_at d c x y i]
  omega

end Parisi.Geometry.Proofs
