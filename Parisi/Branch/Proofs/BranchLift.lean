module
public import Parisi.Branch.Statements.Density

namespace Parisi.Branch.Proofs

private theorem lift_bijective {A B C : Type} {n : ℕ} (f : A × B → C)
    (hf : Function.Bijective f) :
    Function.Bijective (fun y : (Fin n → A) × (Fin n → B) => fun j => f (y.1 j, y.2 j)) := by
  constructor
  · intro y y' h
    have hc : ∀ j, (y.1 j, y.2 j) = (y'.1 j, y'.2 j) := by
      intro j
      have h' : f (y.1 j, y.2 j) = f (y'.1 j, y'.2 j) := congrFun h j
      exact hf.1 h'
    have h1 : y.1 = y'.1 := funext fun j => congrArg Prod.fst (hc j)
    have h2 : y.2 = y'.2 := funext fun j => congrArg Prod.snd (hc j)
    exact Prod.ext h1 h2
  · intro z
    choose p hp using fun j => hf.2 (z j)
    refine ⟨(fun j => (p j).1, fun j => (p j).2), ?_⟩
    funext j
    exact hp j

public theorem BranchLift : Parisi.BranchLiftStatement := by
  intro V _ i n h
  exact lift_bijective (Parisi.Branch.extend i) h

end Parisi.Branch.Proofs
