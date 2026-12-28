module
public import Parisi.Typical.Statements.Regression

namespace Parisi.Typical.Proofs

private lemma signed_dist_le (a b : ℝ) :
    dist (Parisi.signed a) (Parisi.signed b) ≤ dist a b := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have h := (LipschitzWith.projIcc (a := -1) (b := 1) hab).dist_le_mul a b
  simpa [Parisi.signed] using h

private lemma sq_le_sqNorm_coord {n : ℕ} (z : Parisi.Local.Pairs n → ℝ) (i : Parisi.Local.Pairs n) :
    z i ^ 2 ≤ Parisi.Local.sqNorm z := by
  unfold Parisi.Local.sqNorm
  exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
    (Finset.mem_univ i)

private lemma sqNorm_nonneg' {n : ℕ} (z : Parisi.Local.Pairs n → ℝ) :
    0 ≤ Parisi.Local.sqNorm z := by
  unfold Parisi.Local.sqNorm
  exact Finset.sum_nonneg fun j _ => sq_nonneg (z j)

private lemma signed_pi_dist_le {n : ℕ} (x y : Parisi.Local.Pairs n → ℝ) :
    dist (fun i => Parisi.signed (x i)) (fun i => Parisi.signed (y i))
      ≤ Real.sqrt (Parisi.Local.sqNorm (x - y)) := by
  rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
  intro i
  refine (signed_dist_le (x i) (y i)).trans ?_
  rw [Real.dist_eq]
  apply Real.abs_le_sqrt
  have h := sq_le_sqNorm_coord (x - y) i
  simpa using h

private lemma extend_sq_le {n : ℕ} (g : C(Parisi.Typical.Upper n, ℝ)) (K : NNReal)
    (hg : LipschitzWith K g) (x y : Parisi.Local.Pairs n → ℝ) :
    (Parisi.Typical.extendTest g x - Parisi.Typical.extendTest g y) ^ 2
      ≤ (K : ℝ) ^ 2 * Parisi.Local.sqNorm (x - y) := by
  set a : Parisi.Typical.Upper n := fun i => Parisi.signed (x i) with ha
  set b : Parisi.Typical.Upper n := fun i => Parisi.signed (y i) with hb
  have h1 : dist (g a) (g b) ≤ (K : ℝ) * dist a b := hg.dist_le_mul a b
  have h2 : dist a b ≤ Real.sqrt (Parisi.Local.sqNorm (x - y)) := signed_pi_dist_le x y
  have h3 : dist (g a) (g b) ≤ (K : ℝ) * Real.sqrt (Parisi.Local.sqNorm (x - y)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  show (g a - g b) ^ 2 ≤ (K : ℝ) ^ 2 * Parisi.Local.sqNorm (x - y)
  calc (g a - g b) ^ 2 = dist (g a) (g b) ^ 2 := by rw [Real.dist_eq, sq_abs]
    _ ≤ ((K : ℝ) * Real.sqrt (Parisi.Local.sqNorm (x - y))) ^ 2 := by gcongr
    _ = (K : ℝ) ^ 2 * Parisi.Local.sqNorm (x - y) := by
      rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg' (x - y))]

public theorem TypicalLipschitz : Parisi.TypicalLipschitzStatement := by
  intro n g K hg
  unfold Parisi.Local.lip
  intro x y
  exact extend_sq_le g K hg x y

end Parisi.Typical.Proofs
