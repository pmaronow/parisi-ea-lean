module
public import Parisi.Permutations.Statements.Trace

namespace Parisi.Permutations.Proofs

private theorem permTrace_swap_yy {V : Type} [Fintype V] (K B : V → V → ℝ)
    (hK : ∀ i j, K i j = K j i) :
    ∑ x, ∑ y, K x y * B y y = ∑ x, ∑ y, K x y * B x x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [hK b a]

private theorem permTrace_swap_yx {V : Type} [Fintype V] (K B : V → V → ℝ)
    (hK : ∀ i j, K i j = K j i) :
    ∑ x, ∑ y, K x y * B y x = ∑ x, ∑ y, K x y * B x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [hK b a]

public theorem PermTraceFold : Parisi.PermTraceFoldStatement := by
  unfold Parisi.PermTraceFoldStatement
  intro V inst K Q B D hK hD
  have hterm : ∀ x y, K x y * D x y =
      (K x y * B x x + K x y * B y y - K x y * B x y - K x y * B y x) +
        2 * (K x y ^ 2 * (1 - Q x y)) := by
    intro x y
    rw [hD x y]
    ring
  have hL : (∑ x, ∑ y, K x y * D x y) =
      ∑ x, ∑ y, ((K x y * B x x + K x y * B y y - K x y * B x y - K x y * B y x) +
        2 * (K x y ^ 2 * (1 - Q x y))) :=
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
  have h1 := permTrace_swap_yy K B hK
  have h2 := permTrace_swap_yx K B hK
  rw [hL]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination h1 - h2

end Parisi.Permutations.Proofs
