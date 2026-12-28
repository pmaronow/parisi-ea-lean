module
public import Parisi.PinProducts.Statements.Orders

public section
namespace Parisi

theorem PPOrders_of_steps (sz : PPSizeStatement) (degree : PPDegreeStatement)
    (cov : PPCoverTestStatement) (sq : PPSquarefreeStatement)
    (perm : PPPermImageStatement) (cnt : PPCountStatement) : PPOrdersStatement := by
  intro d L B k S T h
  obtain ⟨sub, len, inj⟩ := sz d L B k S T h
  have deg := degree d L B _ sub
  have small := Finset.card_le_card sub
  refine ⟨len.trans small, deg.le.trans small,
    cnt d L B k S (perm d L B k S T h len inj), ?_⟩
  intro p i last e hA
  exact sq p i d L B _ last e hA deg (cov d L B _ sub)

end Parisi
