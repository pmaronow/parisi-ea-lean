module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

open Parisi

private theorem gsPair_lattice_not_diag (d : Dim) (x : Lattice d) (i : Axis d) :
    ¬ (gsPair (gsLatticeStep d) (x, i)).IsDiag := by
  intro h
  simp only [gsPair, Sym2.mk_isDiag_iff] at h
  have h2 : gsLatticeStep d i = 0 := by
    simpa using h.symm
  have h3 := congrFun h2 i
  simp [gsLatticeStep, axis] at h3

private theorem repeat_bondValue_eq {d : Dim} {n : ℕ}
    (w : SpinGlass.Disorder (SpinGlass.Torus d.val n)) (x : Lattice d) (i : Axis d) :
    SpinGlass.bondValue (SpinGlass.repeatDisorder w) (gsPair (gsLatticeStep d) (x, i)) =
      SpinGlass.bondValue w (Sym2.map (SpinGlass.residue n) (gsPair (gsLatticeStep d) (x, i))) := by
  rw [SpinGlass.bondValue, dite_eq_left_of_eq_true (eq_true (gsPair_lattice_not_diag d x i))]
  rfl

public theorem GSRepeatRead : Parisi.GSRepeatReadStatement := by
  unfold Parisi.GSRepeatReadStatement
  intro hpair p d n w
  funext x j
  cases j with
  | none => rfl
  | some i =>
    show SpinGlass.bondValue (SpinGlass.repeatDisorder w) (gsPair (gsLatticeStep d) (x, i)) / coupling p d =
      SpinGlass.bondValue w (gsPair (gsTorusStep d n) (SpinGlass.residue n x, i)) / coupling p d
    rw [repeat_bondValue_eq, (hpair d n x x).2 i]

end Parisi.GibbsSpecification.Proofs
