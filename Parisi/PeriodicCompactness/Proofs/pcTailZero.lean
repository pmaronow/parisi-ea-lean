module
public import Parisi.PeriodicCompactness.Statements.Kernels

namespace Parisi.PeriodicCompactness.Proofs

private theorem residueSize_le_latticeDist_shortest {d : Parisi.Dim} {n : ℕ}
    (z : SpinGlass.Torus d.val n) :
    SpinGlass.residueSize z ≤
      Parisi.latticeDist (SpinGlass.shortestRepresentative z : Parisi.Lattice d) 0 := by
  unfold SpinGlass.residueSize Parisi.latticeDist
  apply Finset.sup_le
  intro i _
  have h := Finset.single_le_sum (f := fun j : Fin d.val =>
      ((SpinGlass.shortestRepresentative z j) - (0 : ℤ)).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa [SpinGlass.shortestRepresentative] using h

private theorem residueSize_le_one_of_latticeDist {d : Parisi.Dim} {n : ℕ}
    (z : SpinGlass.Torus d.val n)
    (h : Parisi.latticeDist (SpinGlass.shortestRepresentative z : Parisi.Lattice d) 0 = 1) :
    SpinGlass.residueSize z ≤ 1 := by
  have := residueSize_le_latticeDist_shortest z
  omega

private theorem pcB_eq_zero_of_one_le {d : Parisi.Dim} {n R : ℕ} (hR : 1 ≤ R)
    (z : SpinGlass.Torus d.val n) (hz : R < SpinGlass.residueSize z) :
    Parisi.pcB d n z = 0 := by
  unfold Parisi.pcB Parisi.pcK
  split_ifs with h
  · exact absurd (residueSize_le_one_of_latticeDist z h) (by omega)
  · rfl

private theorem pcTailZero_term {d : Parisi.Dim} {n R : ℕ} (hR : 1 ≤ R)
    (z : SpinGlass.Torus d.val n) :
    (if R < SpinGlass.residueSize z then ENNReal.ofReal (Real.sqrt (Parisi.pcB d n z)) else 0) = 0 := by
  split_ifs with hz
  · rw [pcB_eq_zero_of_one_le hR z hz, Real.sqrt_zero, ENNReal.ofReal_zero]
  · rfl

public theorem pcTailZero : Parisi.pcTailZeroStatement := by
  unfold Parisi.pcTailZeroStatement
  intro d R hR n
  unfold SpinGlass.torusSqrtTail
  apply Finset.sum_eq_zero
  intro z _
  exact pcTailZero_term hR z

end Parisi.PeriodicCompactness.Proofs
