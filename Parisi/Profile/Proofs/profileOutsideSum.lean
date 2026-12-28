module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

public theorem profileOutsideSum : Parisi.profileOutsideSumStatement := by
  unfold Parisi.profileOutsideSumStatement
  intro V _ _ K i hK
  have hdiag : ∀ x, K x x = 0 := hK.2.2
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : V => j ≠ i) (fun j => K i j)
  have hzero : ∑ j : {j : V // ¬ (j ≠ i)}, K i j.val = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val = i := not_not.mp j.property
    rw [hj]
    exact hdiag i
  unfold Parisi.Local.row
  rw [← hsplit, hzero, add_zero]

end Parisi.Profile.Proofs
