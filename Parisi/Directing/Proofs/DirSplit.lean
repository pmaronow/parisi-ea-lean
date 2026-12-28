module
public import Parisi.Directing.Statements.Fixed

namespace Parisi.Directing.Proofs

private theorem dirSplit_disjoint (n : ℕ) :
    Disjoint (Set.range (fun i : Fin (2 * n) => i.val))
      (Set.range (fun j : Fin 2 => 2 * n + j.val)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, hi⟩ ⟨j, hj⟩
  have h1 := i.isLt
  have h2 := j.isLt
  dsimp only at hi hj
  omega

public theorem DirSplit : Parisi.DirSplitStatement := by
  intro hr X inst a G n f g hF hG
  have key := hr.2.1 X G (2 * n) 2 (fun i : Fin (2 * n) => i.val)
    (fun j : Fin 2 => 2 * n + j.val) (dirSplit_disjoint n)
    (fun y : Fin (2 * n) → X => ∏ j : Fin n,
      f j (a (y ⟨2 * j.val, by have := j.isLt; omega⟩,
        y ⟨2 * j.val + 1, by have := j.isLt; omega⟩)))
    (fun w : Fin 2 → X => g (a (w 0, w 1))) hF hG
  unfold Parisi.replicaEval at key
  exact key

end Parisi.Directing.Proofs
