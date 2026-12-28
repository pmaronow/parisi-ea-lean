module
public import Parisi.RetentionIdentity.Statements.Addition

@[expose] public section
namespace Parisi
open Local

theorem riDeletion_of_sites (valid : riValidStatement) (site : riSiteStatement)
    (field : riFieldMeanStatement) (erase : riErasedStatement) : riDeletionStatement := by
  intro p V _ _ K hK a ha s hs
  let _ : Nonempty s := hs.to_subtype
  have hv := valid V K hK a ha s
  rw [(field p s _ hv).2]
  apply congrArg mean
  funext i
  rw [erase p V K a s i]
  exact (site p s _ hv i).2.2

theorem riWeightContribution_of_deletion (weights : riWeightSumStatement)
    (del : riDeletionStatement) : riWeightContributionStatement := by
  intro p V _ _ _ K hK a ha
  rw [weights V a ha (fun s => riD p (retained K a s))]
  unfold distinguished
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.Nonempty
  · simp only [ite_eq_left hs, del p V K hK a ha s hs]
  · simp only [ite_eq_right hs]

theorem riAddition_of_leaves (sampling : riSamplingStatement) (fin : riFiniteStatement)
    (rel : riRelabelStatement) (prod : riProductRuleStatement) (pair : riSignedPairStepStatement)
    (sum : riWeightSumStepStatement) : riAdditionStatement := by
  obtain ⟨mass, split, fac, _, _, _, bias, _⟩ := sampling
  obtain ⟨_, _, _, valid, site, _, field⟩ := fin
  exact ⟨prod mass, riWeightContribution_of_deletion (sum (pair split fac) bias)
    (riDeletion_of_sites valid site field rel.1)⟩

end Parisi
