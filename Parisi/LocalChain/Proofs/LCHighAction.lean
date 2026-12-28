module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private theorem act_reindex {d : Parisi.Dim} {L : Parisi.Side}
    (A : Parisi.Spatial.Mat d L) (π : Equiv.Perm (Parisi.Torus d L))
    (hA : ∀ x y, A (π x) (π y) = A x y) (v : Parisi.Spatial.Vec d L)
    (x : Parisi.Torus d L) :
    Parisi.Spatial.act A (v ∘ π) x = Parisi.Spatial.act A v (π x) := by
  have h := Equiv.sum_comp π (fun y => A (π x) y * v y)
  simp only [Parisi.Spatial.act, Function.comp_apply]
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hA]

public theorem LCHighAction : Parisi.LCHighActionStatement := by
  intro d L A π hA v x
  exact act_reindex A π hA v x

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighAction : Parisi.LCHighActionStatement := Parisi.LocalChain.Proofs.LCHighAction
