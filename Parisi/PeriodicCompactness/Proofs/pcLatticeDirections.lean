module
public import Parisi.PeriodicCompactness.Statements.Coordinates

namespace Parisi.PeriodicCompactness.Proofs

open Parisi

private theorem axis_apply_self {d : Dim} (i : Axis d) :
    (axis i : Lattice d) i = 1 := by
  simp [axis]

private theorem axis_apply_or {d : Dim} (i j : Axis d) :
    (axis j : Lattice d) i = 0 ∨ (axis j : Lattice d) i = 1 := by
  by_cases h : i = j
  · right
    simp [axis, h]
  · left
    simp [axis, h]

private theorem latticeDist_axis {d : Dim} (i : Axis d) :
    latticeDist (axis i : Lattice d) 0 = 1 := by
  unfold latticeDist
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem latticeDist_neg_axis {d : Dim} (i : Axis d) :
    latticeDist (-(axis i : Lattice d)) 0 = 1 := by
  unfold latticeDist
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem pcK_axis {d : Dim} (i : Axis d) :
    pcK d (axis i : Lattice d) = (2 * (d.val : ℝ))⁻¹ := by
  simp [pcK, latticeDist_axis]

private theorem pcK_neg_axis {d : Dim} (i : Axis d) :
    pcK d (-(axis i : Lattice d)) = (2 * (d.val : ℝ))⁻¹ := by
  simp [pcK, latticeDist_neg_axis]

private theorem pcPair_not_diag {d : Dim} (x : Lattice d) (i : Axis d) :
    ¬ (Sym2.mk x (x + (axis i : Lattice d))).IsDiag := by
  intro hdiag
  have h : x = x + (axis i : Lattice d) := (Sym2.mk_isDiag_iff (x := x)
    (y := x + (axis i : Lattice d))).mp hdiag
  have h3 : x i = x i + (axis i : Lattice d) i := congrFun h i
  rw [axis_apply_self] at h3
  omega

private theorem pcPair_injective {d : Dim} :
    Function.Injective (fun b : Lattice d × Axis d =>
      (Sym2.mk b.1 (b.1 + (axis b.2 : Lattice d)) : Sym2 (Lattice d))) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    have hax : (axis i : Lattice d) = axis j := add_left_cancel h2
    have hij : i = j := by
      by_contra hne
      have h3 := congrFun hax i
      simp [axis, hne] at h3
    subst hij
    rfl
  · exfalso
    have hx : x i = y i + (axis j : Lattice d) i := congrFun h1 i
    have hy : x i + (axis i : Lattice d) i = y i := congrFun h2 i
    have hii := axis_apply_self (d := d) i
    rcases axis_apply_or (d := d) i j with hz | hz <;> omega

public theorem pcLatticeDirections : Parisi.pcLatticeDirectionsStatement := by
  unfold Parisi.pcLatticeDirectionsStatement
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i
    exact pcPair_not_diag x i
  · exact pcPair_injective
  · intro i
    exact pcK_axis i
  · intro i
    exact pcK_neg_axis i

end Parisi.PeriodicCompactness.Proofs
