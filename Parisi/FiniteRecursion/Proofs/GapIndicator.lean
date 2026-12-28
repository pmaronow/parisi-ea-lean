module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

private lemma telescope_fin (n : ℕ) (g : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun k => g k.castSucc)
    simp only [Fin.castSucc_zero] at h
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [h]
    ring

private lemma term_eq (r : ℕ) (q : Grid r) (hq : StrictMono q) (j : Fin (r+1)) (i : Fin r) :
    (Set.Iic (q i.castSucc)).indicator (fun _ => (q i.succ).val - (q i.castSucc).val) (q j) =
      max (q i.succ).val (q j).val - max (q i.castSucc).val (q j).val := by
  have hcs : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hc : (q i.castSucc).val < (q i.succ).val :=
    Subtype.coe_lt_coe.mpr (hq hcs)
  by_cases hj : j ≤ i.castSucc
  · have hjq : q j ≤ q i.castSucc := hq.monotone hj
    have hv : (q j).val ≤ (q i.castSucc).val := Subtype.coe_le_coe.mpr hjq
    have hv2 : (q j).val ≤ (q i.succ).val := le_trans hv hc.le
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr hjq), max_eq_left hv2, max_eq_left hv]
  · have hlt : q i.castSucc < q j := hq (not_le.mp hj)
    have hltv : (q i.castSucc).val < (q j).val := Subtype.coe_lt_coe.mpr hlt
    have hnot : q j ∉ Set.Iic (q i.castSucc) :=
      fun h => (not_le.mpr hlt) (Set.mem_Iic.mp h)
    have hsucc : q i.succ ≤ q j := hq.monotone (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hj))
    have hsuccv : (q i.succ).val ≤ (q j).val := Subtype.coe_le_coe.mpr hsucc
    rw [Set.indicator_of_notMem hnot, max_eq_right hsuccv, max_eq_right hltv.le, sub_self]

public theorem GapIndicator : Parisi.FiniteRecursion.GapIndicatorStatement := by
  intro r q hq j
  have hsum :
      (∑ i : Fin r, (Set.Iic (q i.castSucc)).indicator
        (fun _ => (q i.succ).val - (q i.castSucc).val) (q j)) =
      ∑ i : Fin r, (max (q i.succ).val (q j).val - max (q i.castSucc).val (q j).val) :=
    Finset.sum_congr rfl (fun i _ => term_eq r q hq j i)
  refine hsum.trans ((telescope_fin r (fun k : Fin (r+1) => max (q k).val (q j).val)).trans ?_)
  show max (q (Fin.last r)).val (q j).val - max (q 0).val (q j).val =
    (q (Fin.last r)).val - (q j).val
  have h1 : (q j).val ≤ (q (Fin.last r)).val :=
    Subtype.coe_le_coe.mpr (hq.monotone (Fin.le_last j))
  have h0 : (q 0).val ≤ (q j).val := Subtype.coe_le_coe.mpr (hq.monotone (Fin.zero_le j))
  rw [max_eq_left h1, max_eq_right h0]

end Parisi.FiniteRecursion.Proofs
