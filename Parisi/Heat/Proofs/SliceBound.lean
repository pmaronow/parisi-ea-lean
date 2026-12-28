module
public import Parisi.Heat.Statements.Product

namespace Parisi.Heat.Proofs

open Parisi.Heat

variable {I : Type}

private lemma line_apply_self (q : I → ℝ) (i : I) (r : Rest i → ℝ) (y : ℝ) :
    line q i r y i = y := by
  simp [line, joinAt]

private lemma line_apply_ne (q : I → ℝ) (i j : I) (r : Rest i → ℝ) (y : ℝ) (hj : j ≠ i) :
    line q i r y j = line q i r 0 j := by
  simp [line, joinAt, hj]

public theorem SliceBound : Parisi.Heat.SliceBoundStatement := by
  intro I _ q i r C hC
  classical
  have hS0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, |line q i r 0 j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg _)
  refine ⟨C * (1 + ∑ j ∈ Finset.univ.erase i, |line q i r 0 j|),
    mul_pos hC (by linarith), fun y => ?_⟩
  have h1 := Finset.sum_erase_add Finset.univ (fun j => |line q i r y j|) (Finset.mem_univ i)
  have h2 : ∑ j ∈ Finset.univ.erase i, |line q i r y j|
      = ∑ j ∈ Finset.univ.erase i, |line q i r 0 j| :=
    Finset.sum_congr rfl (fun j hj => by
      rw [line_apply_ne q i j r y (Finset.mem_erase.mp hj).1])
  simp only [line_apply_self] at h1
  have hsum : ∑ j, |line q i r y j| = |y| + ∑ j ∈ Finset.univ.erase i, |line q i r 0 j| := by
    rw [← h1, h2]
    ring
  have hprod : 0 ≤ C * ((∑ j ∈ Finset.univ.erase i, |line q i r 0 j|) * |y|) :=
    mul_nonneg hC.le (mul_nonneg hS0 (abs_nonneg y))
  unfold Parisi.Local.envelope
  rw [hsum]
  apply Real.exp_le_exp.mpr
  nlinarith [hprod]

end Parisi.Heat.Proofs
