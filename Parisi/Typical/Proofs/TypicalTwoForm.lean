module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

private def indVec {N : ℕ} (a b : Fin N) (s : ℝ) (k : Fin N) : ℝ :=
  (if k = a then 1 else 0) + (if k = b then s else 0)

private theorem indVec_quad {N : ℕ} (g : Fin N → Fin N → ℝ) (a b : Fin N) (s : ℝ) :
    ∑ k, ∑ l, indVec a b s k * indVec a b s l * g k l
      = g a a + s * g a b + s * g b a + s ^ 2 * g b b := by
  have L1 : ∀ k : Fin N, ∑ l, indVec a b s l * g k l = g k a + s * g k b := by
    intro k
    simp [indVec, add_mul, Finset.sum_add_distrib, ite_mul]
  have L2 : ∑ k, indVec a b s k * (g k a + s * g k b)
      = g a a + s * g a b + s * g b a + s ^ 2 * g b b := by
    simp [indVec, add_mul, mul_add, Finset.sum_add_distrib, ite_mul]
    ring
  calc ∑ k, ∑ l, indVec a b s k * indVec a b s l * g k l
      = ∑ k, indVec a b s k * ∑ l, indVec a b s l * g k l := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
    _ = ∑ k, indVec a b s k * (g k a + s * g k b) :=
        Finset.sum_congr rfl (fun k _ => by rw [L1 k])
    _ = g a a + s * g a b + s * g b a + s ^ 2 * g b b := L2

public theorem TypicalTwoForm : Parisi.TypicalTwoFormStatement := by
  intro c R hR hdiag i j s
  obtain ⟨hsym, hpos⟩ := hR
  have hba : (R j i).val = (R i j).val := by rw [hsym j i]
  have hii : (R i i).val = 1 := hdiag i
  have hjj : (R j j).val = 1 := hdiag j
  have hi : i < max i j + 1 := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < max i j + 1 := Nat.lt_succ_of_le (le_max_right i j)
  have h : 0 ≤ ∑ k : Fin (max i j + 1), ∑ l : Fin (max i j + 1),
      indVec (⟨i, hi⟩ : Fin (max i j + 1)) (⟨j, hj⟩ : Fin (max i j + 1)) s k *
        indVec (⟨i, hi⟩ : Fin (max i j + 1)) (⟨j, hj⟩ : Fin (max i j + 1)) s l *
        (R k.val l.val).val :=
    hpos (max i j + 1) (indVec (⟨i, hi⟩ : Fin (max i j + 1)) (⟨j, hj⟩ : Fin (max i j + 1)) s)
  have hsum : ∑ k : Fin (max i j + 1), ∑ l : Fin (max i j + 1),
      indVec (⟨i, hi⟩ : Fin (max i j + 1)) (⟨j, hj⟩ : Fin (max i j + 1)) s k *
        indVec (⟨i, hi⟩ : Fin (max i j + 1)) (⟨j, hj⟩ : Fin (max i j + 1)) s l *
        (R k.val l.val).val
      = (R i i).val + s * (R i j).val + s * (R j i).val + s ^ 2 * (R j j).val :=
    indVec_quad (fun k l => (R k.val l.val).val) _ _ s
  rw [hsum, hii, hjj, hba] at h
  linarith
end Parisi.Typical.Proofs
