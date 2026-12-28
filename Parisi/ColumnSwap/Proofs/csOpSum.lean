module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs
open Parisi.Spatial

private theorem act_add_apply {d : Dim} {L : Side} (A B : Mat d L) (v : Vec d L) :
    act (A + B) v = act A v + act B v := by
  funext x
  simp only [act, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem sizeSq_nonneg_aux {d : Dim} {L : Side} (v : Vec d L) : 0 ≤ sizeSq v := by
  unfold sizeSq
  exact Finset.sum_nonneg fun x _ => sq_nonneg _

private theorem opBound_zero_aux (d : Dim) (L : Side) : OpBound (0 : Mat d L) 0 := by
  refine ⟨le_refl _, fun v => ?_⟩
  have h : act (0 : Mat d L) v = 0 := by
    funext x
    simp [act]
  rw [h]
  simp [sizeSq]

private theorem opBound_add_aux (htri : csTriangleStatement) {d : Dim} {L : Side}
    {A B : Mat d L} {a b : ℝ} (hA : OpBound A a) (hB : OpBound B b) :
    OpBound (A + B) (a + b) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [act_add_apply]
  exact (htri (d := d) (L := L) (act A v) (act B v) a b (sizeSq v) hA.1 hB.1
    (sizeSq_nonneg_aux v) (hA.2 v) (hB.2 v)).1

private theorem opSum_aux (htri : csTriangleStatement) {d : Dim} {L : Side}
    (f : Cut d L → Mat d L) (a : ℝ) :
    ∀ l : List (Cut d L), (∀ c ∈ l, OpBound (f c) (4 * c.mid.width * a)) →
      OpBound (l.map f).sum (4 * ((l.map fun c => c.mid.width).sum : ℕ) * a)
  | [], _ => by
      simpa using opBound_zero_aux d L
  | c :: l, h => by
      have hc : OpBound (f c) (4 * (c.mid.width : ℝ) * a) := h c (by simp)
      have ih := opSum_aux htri f a l (fun c' hc' => h c' (by simp [hc']))
      have key := opBound_add_aux htri hc ih
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have e : 4 * ((c.mid.width : ℝ) + ((l.map fun c => c.mid.width).sum : ℕ)) * a
          = 4 * (c.mid.width : ℝ) * a + 4 * ((l.map fun c => c.mid.width).sum : ℕ) * a := by
        ring
      rw [e]
      exact key

public theorem csOpSum : Parisi.csOpSumStatement := by
  intro htri d L l f a _ hl
  exact opSum_aux htri f a l hl

end Parisi.ColumnSwap.Proofs
