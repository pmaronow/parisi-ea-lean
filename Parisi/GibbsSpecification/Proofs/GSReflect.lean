module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

private theorem fitsTorus_of_radius_le_one {d n : ℕ} (hn : 0 < n) {x : SpinGlass.Lattice d}
    (hx : SpinGlass.latticeRadius x ≤ 1) : SpinGlass.fitsTorus n x := by
  unfold SpinGlass.fitsTorus
  intro i
  have hi : (x i).natAbs ≤ SpinGlass.latticeRadius x :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  omega

public theorem GSReflect : Parisi.GSReflectStatement := by
  intro hS d n hn z hz
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Set.mem_range.mp h
    have hfit : SpinGlass.fitsTorus n z := fitsTorus_of_radius_le_one hn hz
    have hfitA : SpinGlass.fitsTorus n (gsSigned (gsLatticeStep d) a) :=
      fitsTorus_of_radius_le_one hn ((hS d a).1)
    have hres : SpinGlass.residue n (gsSigned (gsLatticeStep d) a) = gsSigned (gsTorusStep d n) a :=
      ((hS d a).2 n hn).1
    refine Set.mem_range.mpr ⟨a, ?_⟩
    calc gsSigned (gsLatticeStep d) a
        = SpinGlass.shortestRepresentative (SpinGlass.residue n (gsSigned (gsLatticeStep d) a)) :=
          (SpinGlass.shortestRepresentative_residue hfitA).symm
      _ = SpinGlass.shortestRepresentative (SpinGlass.residue n z) := by rw [hres, ← ha]
      _ = z := SpinGlass.shortestRepresentative_residue hfit
  · intro h
    obtain ⟨a, rfl⟩ := Set.mem_range.mp h
    exact Set.mem_range.mpr ⟨a, ((hS d a).2 n hn).1.symm⟩

end Parisi.GibbsSpecification.Proofs
