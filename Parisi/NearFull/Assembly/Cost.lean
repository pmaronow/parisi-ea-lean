module
public import Parisi.NearFull.Statements.Cost

@[expose] public section
namespace Parisi
open Local

theorem nfDoubleCost_of_fibers (fiber : nfFiberStatement) (twice : nfDoubleStatement)
    (edge : nfEdgeDeltaStatement) : nfDoubleCostStatement := by
  intro p V _ _ K B hK hB
  have h := edge p V K B hK hB
  exact twice V (fiber V) _ (nfDelta p K B) h.1 h.2

theorem nfCostBound_of_charge (valid : nfValidStatement) (doubleCost : nfDoubleCostStatement)
    (charge : nfChargeStatement) (sum : nfChargeSumStatement) (bounds : nfChargeBoundsStatement)
    (normalize : nfNormalizeStatement) : nfCostBoundStatement := by
  intro p V _ _ _ K C α s hK hC hα
  have hB := (valid V K α s hK hα).2
  obtain ⟨hr, hu⟩ := bounds V K C s hC
  refine normalize _ _ _ _ _ _ _ _ Fintype.card_pos p.ht (sq_nonneg _) ?_ hr hu
  rw [← doubleCost p V K _ hK hB, ← sum V K hK p.t (nfScale α) (nfGone s)]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => charge p V K α s hK hα i j

theorem nfClose_of_cost (bound : nfCostBoundStatement) (squeeze : nfSqueezeStatement) :
    nfCloseStatement := by
  intro p C D α s hD hpos ha hf
  unfold closeCost
  apply squeeze p.t C.val α _ _ ha hf
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  · exact fun n => bound p _ _ C (α n) (s n) (D n).valid (hD.1 n) (hpos n)

end Parisi
