module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs
open Spatial Contracts

public theorem LCRowFormBudget : Parisi.LCRowFormBudgetStatement := by
  intro hSite hSites hSums d L s a b n ha hb hsum hrad
  have hW := hSums (d := d) (L := L) 1 (Parisi.lcRowCoeff s) (Parisi.lcSite a b)
  have hvalid : (Parisi.lcRowForm s a b).Valid n (radius s + 1) := by
    refine hSites 1 n _ (Parisi.lcRowCoeff s) (Parisi.lcSite a b) ?_
    intro t ht
    refine ⟨(hSite (d := d) (L := L) a b n _ t).1 ha hb (hrad t ht), ?_⟩
    exact le_refl _
  have hmass : (Parisi.lcRowForm s a b).mass = ∑ t, |Parisi.lcRowCoeff s t| := by
    change (Parisi.lcWeighted 1 (Parisi.lcRowCoeff s) (Parisi.lcSite a b)).mass = _
    rw [hW.1]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [(hSite (d := d) (L := L) a b n 0 t).2.1, mul_one]
  exact ⟨hvalid, by rw [hmass]; exact hsum⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCRowFormBudget : Parisi.LCRowFormBudgetStatement :=
  Parisi.LocalChain.Proofs.LCRowFormBudget
