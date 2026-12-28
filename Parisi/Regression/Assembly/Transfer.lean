module
public import Parisi.Regression.Statements.Transfer

public section
namespace Parisi

theorem RegLift_of_transport (move : RegTransportStatement) (old : RegOldFubiniStatement)
    (change : RegChangeImageStatement) (fresh : RegNewFubiniStatement) :
    RegLiftStatement := by
  intro rep shift p C s E _ _ _ f hf h
  obtain ⟨h₁,h₂,ho,hn,he⟩ := move rep shift p C s
  have b := old p C s h₁ ho E f hf h
  have t := change _ _ _ E _ _ _ _ f ho hn hf he b.1
  have r := fresh p C s h₂.2.2.2.1 E f t.1
  exact ⟨t.1, r.1, b.2.trans (t.2.trans r.2)⟩

end Parisi
