module
public import Parisi.PeriodicCompactness.Statements.Lift

namespace Parisi.PeriodicCompactness.Proofs

open Parisi

private theorem bondValue_repeat_of_not_isDiag {d n : ℕ}
    (ω : SpinGlass.Disorder (SpinGlass.Torus d n))
    (e : Sym2 (SpinGlass.Lattice d)) (h : ¬ e.IsDiag) :
    SpinGlass.bondValue (SpinGlass.repeatDisorder ω) e =
      SpinGlass.bondValue ω (Sym2.map (SpinGlass.residue n) e) := by
  unfold SpinGlass.bondValue
  rw [dite_eq_left h]
  rfl

private theorem residue_add_axis {d : Dim} (n : ℕ) (x : Lattice d) (i : Axis d) :
    SpinGlass.residue (n + 1) (x + axis i) =
      SpinGlass.residue (n + 1) x + (axis i : SpinGlass.Torus d.val (n + 1)) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [SpinGlass.residue, axis]
  · simp [SpinGlass.residue, axis, h]

private theorem not_isDiag_axis {d : Dim} (x : Lattice d) (i : Axis d) :
    ¬ (Sym2.mk x (x + axis i)).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  intro h
  have hi := congrFun h i
  simp [axis] at hi

public theorem pcReadRepeat : Parisi.pcReadRepeatStatement := by
  intro p d n ω
  funext x j
  cases j with
  | none => rfl
  | some i =>
    show SpinGlass.bondValue (SpinGlass.repeatDisorder (d := d.val) (n := n + 1) ω)
        (Sym2.mk x (x + axis i)) / coupling p d =
      SpinGlass.bondValue ω (Sym2.mk (reduceSide (pcSide n) x)
        (reduceSide (pcSide n) x + axis i)) / coupling p d
    rw [bondValue_repeat_of_not_isDiag (d := d.val) (n := n + 1) ω _
      (not_isDiag_axis x i), Sym2.map_mk, residue_add_axis]
    rfl

end Parisi.PeriodicCompactness.Proofs
