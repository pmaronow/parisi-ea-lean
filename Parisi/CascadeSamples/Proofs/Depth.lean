module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

private theorem height_eq_of_le {r : ℕ} (q : Fin (r+1) → Parisi.UnitQ) (k : ℕ) (hk : k ≤ r) :
    height q k = (q ⟨k, by omega⟩).val := by
  unfold height point
  congr 2
  exact Fin.ext (Nat.min_eq_left hk)

private theorem height_zero {r : ℕ} (q : Fin (r+1) → Parisi.UnitQ) :
    height q 0 = (q 0).val := by
  simp [height_eq_of_le q 0 (Nat.zero_le r)]

private theorem summand_eq {r : ℕ} (q : Fin (r+1) → Parisi.UnitQ)
    (α β : Parisi.Cascade.Branches r) (d : ℕ)
    (hiff : ∀ i : Fin r, Parisi.Cascade.child α i = Parisi.Cascade.child β i ↔ i.val + 1 ≤ d)
    (i : Fin r) :
    (if Parisi.Cascade.child α i = Parisi.Cascade.child β i then
        (q i.succ).val - (q i.castSucc).val else 0) =
      (height q (i.val+1) - height q i.val) * (if i.val + 1 ≤ d then (1:ℝ) else 0) := by
  have hi : i.val + 1 ≤ r := by
    have := i.isLt
    omega
  have h1 : height q (i.val+1) = (q i.succ).val :=
    (height_eq_of_le q (i.val+1) hi).trans rfl
  have h0 : height q i.val = (q i.castSucc).val :=
    (height_eq_of_le q i.val (le_of_lt i.isLt)).trans rfl
  rw [h1, h0]
  by_cases h : i.val + 1 ≤ d
  · simp [(hiff i).2 h, h]
  · have hne : ¬ Parisi.Cascade.child α i = Parisi.Cascade.child β i :=
      fun e => h ((hiff i).1 e)
    simp [hne, h]

public theorem Depth : Parisi.CascadeSamples.DepthStatement := by
  unfold Parisi.CascadeSamples.DepthStatement
  intro r q α β d hd hiff
  unfold Parisi.Cascade.depthValue
  rw [Finset.sum_congr rfl (fun i _ => summand_eq q α β d hiff i), ← height_zero q]
  exact OAI.IsingPerceptron.sum_prefix_telescope r d hd (height q)

end Parisi.CascadeSamples.Proofs
