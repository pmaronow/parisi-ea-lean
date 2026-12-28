module
public import Parisi.FiniteRecursion.Statements.Rows

namespace Parisi.FiniteRecursion.Proofs

open Parisi.Cascade
open Set

private theorem sum_succ_sub_castSucc (n : ℕ) (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero =>
    have hl : (Fin.last 0 : Fin (0+1)) = 0 := rfl
    simp [hl]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun j => f j.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero, Fin.succ_last] at h ⊢
    linarith

private theorem gap_nonneg {r : ℕ} {q : Fin (r+1) → UnitQ} (hq : StrictMono q) (i : Fin r) :
    0 ≤ (q i.succ).val - (q i.castSucc).val := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have h : q i.castSucc < q i.succ := hq hlt
  have h' : (q i.castSucc).val < (q i.succ).val := h
  linarith

private theorem gap_total {r : ℕ} (q : Fin (r+1) → UnitQ) :
    ∑ i : Fin r, ((q i.succ).val - (q i.castSucc).val) =
      (q (Fin.last r)).val - (q 0).val :=
  sum_succ_sub_castSucc r (fun i => (q i).val)

private theorem selected_bounds {r : ℕ} {q : Fin (r+1) → UnitQ} (hq : StrictMono q)
    (α β : Branches r) :
    0 ≤ ∑ i : Fin r, (if child α i = child β i then
        (q i.succ).val - (q i.castSucc).val else 0) ∧
    ∑ i : Fin r, (if child α i = child β i then
        (q i.succ).val - (q i.castSucc).val else 0) ≤
      (q (Fin.last r)).val - (q 0).val := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    split_ifs with h
    · exact gap_nonneg hq i
    · exact le_rfl
  · rw [← gap_total q]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · exact le_rfl
    · exact gap_nonneg hq i

private theorem depth_mem {r : ℕ} {q : Fin (r+1) → UnitQ} (hq : StrictMono q)
    (α β : Branches r) :
    0 ≤ depthValue q α β ∧ depthValue q α β ≤ (q (Fin.last r)).val := by
  unfold depthValue
  have hb := selected_bounds hq α β
  have h0 : 0 ≤ (q 0).val := (q 0).property.1
  have ht := gap_total q
  constructor
  · linarith [hb.1]
  · linarith [hb.2]

private theorem depth_self {r : ℕ} (q : Fin (r+1) → UnitQ) (α : Branches r) :
    depthValue q α α = (q (Fin.last r)).val := by
  unfold depthValue
  have hsum : ∑ i : Fin r, (if child α i = child α i then
      (q i.succ).val - (q i.castSucc).val else 0) =
      (q (Fin.last r)).val - (q 0).val := by
    rw [← gap_total q]
    exact Finset.sum_congr rfl (fun i _ => by simp)
  rw [hsum]
  ring

private theorem signed_val_of_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (signed x).val = x := by
  unfold signed
  rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx]

public theorem Depth : Parisi.FiniteRecursion.DepthStatement := by
  unfold Parisi.FiniteRecursion.DepthStatement
  intro r q hq α β
  obtain ⟨hlo, hhi⟩ := depth_mem hq α β
  refine ⟨⟨hlo, hhi⟩, depth_self q α, ?_⟩
  apply signed_val_of_mem
  have hl1 : (q (Fin.last r)).val ≤ 1 := (q (Fin.last r)).property.2
  exact ⟨by linarith, by linarith⟩

end Parisi.FiniteRecursion.Proofs
