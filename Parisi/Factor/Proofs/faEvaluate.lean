module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

private theorem faEvaluate_sign_decide (x y : Bool) :
    Parisi.sign (decide (x = y)) = Parisi.sign x * Parisi.sign y := by
  cases x <;> cases y <;> simp [Parisi.sign]

private theorem faEvaluate_block (V : Type) [Fintype V] (n : ℕ) (K : Parisi.Profile V)
    (σ : ℕ → Parisi.Spin V) (i : V) (m : Parisi.Local.Pairs n) :
    Parisi.faBlock K (Parisi.faU n σ) i m =
      Parisi.weighted (K i) σ m.val.1.val m.val.2.val := by
  unfold Parisi.faBlock Parisi.weighted
  apply Finset.sum_congr rfl
  intro j _
  simp only [Parisi.faU, Parisi.u, faEvaluate_sign_decide]

public theorem faEvaluate : Parisi.faEvaluateStatement := by
  intro V _ n K F i σ
  unfold Parisi.faValue Parisi.Local.readOff
  congr 1
  funext m
  exact faEvaluate_block V n K σ i m

end Parisi.Factor.Proofs
