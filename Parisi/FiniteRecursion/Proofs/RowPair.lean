module
public import Parisi.FiniteRecursion.Statements.Rows

namespace Parisi.FiniteRecursion.Proofs

open Parisi.FiniteRecursion Parisi.Cascade Parisi.Contracts

private theorem row_none_eq {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (j : Fin n) :
    row p q a j none = Real.sqrt (rootVar p q) := rfl

private theorem row_inl_eq {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (j : Fin n) (u : Used a) :
    row p q a j (some (.inl u)) =
      if u.2.val = child (a j) u.1 then Real.sqrt (gaps p q u.1) else 0 := rfl

private theorem row_inr_eq {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (j m : Fin n) :
    row p q a j (some (.inr m)) = if m = j then Real.sqrt (lastVar p q) else 0 := rfl

private theorem rowPair_fiber {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (j k : Fin n) (i : Fin r) (hgi : 0 ≤ gaps p q i) :
    (∑ b : seen a i,
        row p q a j (some (.inl ⟨i, b⟩)) * row p q a k (some (.inl ⟨i, b⟩))) =
      if child (a j) i = child (a k) i then gaps p q i else 0 := by
  have hx : child (a j) i ∈ seen a i := by
    unfold seen
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  rw [Fintype.sum_eq_single (⟨child (a j) i, hx⟩ : seen a i)]
  · by_cases h : child (a j) i = child (a k) i
    · simp [row_inl_eq, h, Real.mul_self_sqrt hgi]
    · simp [row_inl_eq, h]
  · intro b hb
    have hne : b.val ≠ child (a j) i := fun h => hb (Subtype.ext h)
    simp [row_inl_eq, hne]

private theorem rowPair_inl {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (j k : Fin n) (hg : ∀ i, 0 ≤ gaps p q i) :
    (∑ u : Used a, row p q a j (some (.inl u)) * row p q a k (some (.inl u))) =
      ∑ i : Fin r, if child (a j) i = child (a k) i then gaps p q i else 0 := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => rowPair_fiber p q a j k i (hg i))

private theorem rowPair_inr {r n : ℕ} (p : Parameters) (q : Grid r) (a : Labels r n)
    (j k : Fin n) (hL : 0 ≤ lastVar p q) :
    (∑ m : Fin n, row p q a j (some (.inr m)) * row p q a k (some (.inr m))) =
      if j = k then lastVar p q else 0 := by
  rw [Finset.sum_eq_single j]
  · simp only [row_inr_eq]
    by_cases h : j = k <;> simp [h, Real.mul_self_sqrt hL]
  · intro m _ hm
    simp [row_inr_eq, hm]
  · intro h
    exact absurd (Finset.mem_univ j) h

public theorem RowPair : Parisi.FiniteRecursion.RowPairStatement := by
  intro hgap p r n q hq a j k
  obtain ⟨h0, hL, hg, -⟩ := hgap p r q hq
  have hsplit :
      (∑ i : Fin r, if child (a j) i = child (a k) i then gaps p q i else 0) =
        p.t * ∑ i : Fin r,
          if child (a j) i = child (a k) i then (q i.succ).val - (q i.castSucc).val else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : child (a j) i = child (a k) i <;> simp [gaps, h]
  rw [Fintype.sum_option, Fintype.sum_sum_type, rowPair_inl p q a j k hg,
    rowPair_inr p q a j k hL, hsplit]
  simp only [row_none_eq, Real.mul_self_sqrt h0]
  unfold depthValue rootVar
  ring

end Parisi.FiniteRecursion.Proofs
