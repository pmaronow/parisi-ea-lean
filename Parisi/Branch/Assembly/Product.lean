module
public import Parisi.Branch.Statements.Product

public section
namespace Parisi
open Branch

theorem branchFacts_of_product (p : BranchProductStatement) (m : BranchMarginalStatement)
    (t : BranchTailStatement) (d : BranchTotalStatement) : BranchFactsStatement := by
  intro X inst n w M hn hw hM
  obtain ⟨h, e⟩ := p X n w hw
  obtain ⟨hm, hd⟩ := d X n w M hn hw hM e
  exact ⟨h, hm, t X n w M hn (fun j => m X n w hw e j M), hd⟩

theorem branchPoint_of_bounds (p : BranchCrossStatement) (q : BranchInverseStatement)
    (r : BranchNegativeStatement) : BranchPointStatement := by
  intro X n M m s hM hm hs u
  have hp : ∀ j, 0 ≤ other M u j := by
    intro j
    unfold other
    split
    · exact le_rfl
    · exact hM _
  exact r n s m (tail M u) _ hs hm (Finset.sum_nonneg fun j _ => hp j)
    (p n (other M u) s hp hs) (q n _ (mul_nonneg hs hm))

theorem branchRemainder_of_masses (f : BranchFactsStatement) (p : BranchPointStatement)
    (v : BranchSignedStatement) (b : BranchAbsoluteStatement) : BranchRemainderStatement := by
  intro X inst n w M hn hw hM
  have h := f X n w M hn hw hM
  exact ⟨h, fun s hs => b X n w M h s hs
    (p X n M _ s hM h.2.1 hs) (v X n w M h s hs)⟩

theorem branchTaylor_of_remainder (r : BranchRemainderStatement)
    (t : BranchTransferStatement) : BranchTaylorStatement := by
  intro X inst n w M E B hn hw hM hB hE
  obtain ⟨hf, he⟩ := r X n w M hn hw hM
  exact ⟨hf, t X n w M E B hB hE hf he⟩

end Parisi
