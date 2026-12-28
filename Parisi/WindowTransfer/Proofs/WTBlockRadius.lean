module
public import Parisi.WindowTransfer.Statements.Bound

namespace Parisi.WindowTransfer.Proofs

open Parisi

private lemma wtSquare_nonneg {k n : ℕ} (s : Fin k × Fin n × Fin n) (Y Z : Fin k → Block 1 n) :
    0 ≤ wtSquare s Y Z := by
  unfold wtSquare
  exact sq_nonneg _

private lemma wtSquare_le_sum {k n : ℕ} (Y Z : Fin k → Block 1 n) (l : Fin k) (i j : Fin n) :
    wtSquare (l, i, j) Y Z ≤ ∑ s, wtSquare s Y Z :=
  Finset.single_le_sum (fun s _ => wtSquare_nonneg s Y Z) (Finset.mem_univ _)

private lemma entry_dist_lt {k n : ℕ} (Y Z : Fin k → Block 1 n) (δ : ℝ) (hδ : 0 < δ)
    (hsum : ∑ s, wtSquare s Y Z < δ ^ 2) (l : Fin k) (i j : Fin n) :
    dist (Y l i j) (Z l i j) < δ := by
  have hsq : wtSquare (l, i, j) Y Z < δ ^ 2 :=
    lt_of_le_of_lt (wtSquare_le_sum Y Z l i j) hsum
  have hsq' : ((Y l i j).val - (Z l i j).val) ^ 2 < δ ^ 2 := hsq
  have habs : |(Y l i j).val - (Z l i j).val| < δ :=
    abs_lt_of_sq_lt_sq hsq' hδ.le
  rw [Subtype.dist_eq, Real.dist_eq]
  exact habs

public theorem WTBlockRadius : Parisi.WTBlockRadiusStatement := by
  unfold Parisi.WTBlockRadiusStatement
  intro k n Y Z δ hδ hsum
  rw [dist_pi_lt_iff hδ]
  intro l
  rw [dist_pi_lt_iff hδ]
  intro i
  rw [dist_pi_lt_iff hδ]
  intro j
  exact entry_dist_lt Y Z δ hδ hsum l i j

end Parisi.WindowTransfer.Proofs
