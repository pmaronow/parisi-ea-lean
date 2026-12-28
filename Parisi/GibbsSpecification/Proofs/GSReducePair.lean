module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

private theorem residue_sub_gs (d : Dim) (n : ℕ) (x y : Lattice d) :
    SpinGlass.residue n (y - x) = SpinGlass.residue n y - SpinGlass.residue n x := by
  funext i
  simp only [SpinGlass.residue, Pi.sub_apply, Int.cast_sub]

private theorem residue_axis_gs (d : Dim) (n : ℕ) (x : Lattice d) (i : Axis d) :
    SpinGlass.residue n (x + gsLatticeStep d i) =
      SpinGlass.residue n x + gsTorusStep d n i := by
  funext j
  simp only [SpinGlass.residue, gsLatticeStep, gsTorusStep, axis, Pi.add_apply]
  by_cases h : j = i
  · simp [h]
  · simp [h]

public theorem GSReducePair : Parisi.GSReducePairStatement := by
  intro d n x y
  refine ⟨residue_sub_gs d n x y, fun i => ?_⟩
  show Sym2.map (SpinGlass.residue n) (Sym2.mk x (x + gsLatticeStep d i)) =
    Sym2.mk (SpinGlass.residue n x) (SpinGlass.residue n x + gsTorusStep d n i)
  rw [Sym2.map_mk, residue_axis_gs]

end Parisi.GibbsSpecification.Proofs

namespace Parisi

public theorem GSReducePair : Parisi.GSReducePairStatement :=
  Parisi.GibbsSpecification.Proofs.GSReducePair

end Parisi
