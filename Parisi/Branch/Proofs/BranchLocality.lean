module
public import Parisi.Branch.Statements.Link

namespace Parisi.Branch.Proofs

public theorem BranchLocality : Parisi.BranchLocalityStatement := by
  unfold Parisi.BranchLocalityStatement Parisi.Branch.isBlockTest
  intro n V _ F w σ τ h
  dsimp only
  have key : ∀ i : Parisi.Local.Pairs n,
      Parisi.weighted w σ i.val.1.val i.val.2.val =
        Parisi.weighted w τ i.val.1.val i.val.2.val := by
    intro i
    unfold Parisi.weighted Parisi.u
    rw [h _ i.val.1.isLt, h _ i.val.2.isLt]
  unfold Parisi.Local.readOff
  congr 1
  funext i
  exact key i

end Parisi.Branch.Proofs
