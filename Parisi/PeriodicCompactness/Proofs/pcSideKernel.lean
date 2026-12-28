module
public import Parisi.PeriodicCompactness.Statements.Kernels

namespace Parisi.PeriodicCompactness.Proofs

private theorem valMinAbs_natAbs_eq_min_zero (m : ℕ) [NeZero m] (a : ZMod m) :
    a.valMinAbs.natAbs = min (0 - a).val (a - 0).val := by
  rw [zero_sub, sub_zero, ZMod.valMinAbs_natAbs_eq_min]
  by_cases h : a = 0
  · subst h
    simp
  · rw [ZMod.neg_val]
    simp only [h, ↓reduceIte]
    exact min_comm _ _

private theorem latticeDist_shortest_zero (d : Parisi.Dim) (n : ℕ)
    (z : SpinGlass.Torus d.val (n + 1)) :
    Parisi.latticeDist (SpinGlass.shortestRepresentative z) 0 =
      Parisi.torusDist (0 : Parisi.Torus d (Parisi.pcSide n)) z := by
  unfold Parisi.latticeDist Parisi.torusDist
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [SpinGlass.shortestRepresentative, Pi.zero_apply, sub_zero]
  exact valMinAbs_natAbs_eq_min_zero (m := n + 3) (z i)

public theorem pcSideKernel : Parisi.pcSideKernelStatement := by
  intro d n
  funext z
  have h := latticeDist_shortest_zero d n z
  simp only [Parisi.pcB, Parisi.pcK, Parisi.torusK, h]

end Parisi.PeriodicCompactness.Proofs
