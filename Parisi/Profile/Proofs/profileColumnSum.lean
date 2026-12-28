module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open Parisi

public theorem profileColumnSum : Parisi.profileColumnSumStatement := by
  intro V _ _ i hbij f
  have hsum : ∑ e, f e = ∑ p : ProfileParts i, f (profileColumn i p) :=
    (Equiv.sum_comp (Equiv.ofBijective (profileColumn i) hbij) f).symm
  rw [hsum, Fintype.sum_sum_type (f := fun p => f (profileColumn i p)),
    Fintype.sum_sum_type (f := fun x => f (profileColumn i (Sum.inr x))),
    Fintype.sum_unique]
  rfl

end Parisi.Profile.Proofs
