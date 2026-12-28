module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

open Parisi

private theorem gsShort_radius (d : Dim) (a : Axis d × Bool) :
    SpinGlass.latticeRadius (gsSigned (gsLatticeStep d) a) ≤ 1 := by
  unfold SpinGlass.latticeRadius
  apply Finset.sup_le
  intro j _
  obtain ⟨i, s⟩ := a
  cases s <;> by_cases hj : j = i <;> simp [gsSigned, gsLatticeStep, axis, hj]

private theorem gsShort_residue (d : Dim) (n : ℕ) (a : Axis d × Bool) :
    SpinGlass.residue n (gsSigned (gsLatticeStep d) a) = gsSigned (gsTorusStep d n) a := by
  funext j
  obtain ⟨i, s⟩ := a
  cases s <;> by_cases hj : j = i <;>
    simp [SpinGlass.residue, gsSigned, gsLatticeStep, gsTorusStep, axis, hj]

private theorem gsShort_fits {d : ℕ} {n : ℕ} {x : SpinGlass.Lattice d} (hn : 0 < n)
    (hx : SpinGlass.latticeRadius x ≤ 1) : SpinGlass.fitsTorus n x := by
  intro i
  have hi : (x i).natAbs ≤ SpinGlass.latticeRadius x :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  omega

public theorem GSShort : Parisi.GSShortStatement := by
  unfold Parisi.GSShortStatement
  intro d a
  refine ⟨gsShort_radius d a, fun n hn => ⟨gsShort_residue d n a, ?_⟩⟩
  have hfit := gsShort_fits hn (gsShort_radius d a)
  have hres := SpinGlass.shortestRepresentative_residue hfit
  have hsize : SpinGlass.residueSize (SpinGlass.residue n (gsSigned (gsLatticeStep d) a)) =
      SpinGlass.latticeRadius
        (SpinGlass.shortestRepresentative (SpinGlass.residue n (gsSigned (gsLatticeStep d) a))) :=
    rfl
  rw [← gsShort_residue d n a, hsize, hres]
  exact gsShort_radius d a

end Parisi.GibbsSpecification.Proofs
