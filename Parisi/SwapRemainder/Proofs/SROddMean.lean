module
public import Parisi.SwapRemainder.Statements.OddTools

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

private theorem mean_expect_eq {d : Dim} {L : Side} (p : Parameters) (i : System) {n : ℕ}
    (q : SRTuple d L n → ℝ)
    (hq : ∀ F : Test d L, First n F →
      expect (d := d) (L := L) p i ∅ F = ∑ z, q z * F (sRFill z))
    (U : Spatial.Field d L) (hU : Spatial.FieldFirst n U) :
    mean (fun x => expect (d := d) (L := L) p i ∅ (fun σ => U σ x)) =
      (∑ z, q z * ∑ x, U (sRFill z) x) / (Fintype.card (Torus d L) : ℝ) := by
  have h1 : ∀ x, expect (d := d) (L := L) p i ∅ (fun σ => U σ x) =
      ∑ z, q z * U (sRFill z) x :=
    fun x => hq _ (hU x)
  have hsum : (∑ x, expect (d := d) (L := L) p i ∅ (fun σ => U σ x)) =
      ∑ z, q z * ∑ x, U (sRFill z) x := by
    calc (∑ x, expect (d := d) (L := L) p i ∅ (fun σ => U σ x))
        = ∑ x, ∑ z, q z * U (sRFill z) x := Finset.sum_congr rfl fun x _ => h1 x
      _ = ∑ z, ∑ x, q z * U (sRFill z) x := Finset.sum_comm
      _ = ∑ z, q z * ∑ x, U (sRFill z) x :=
          Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  show (∑ x, expect (d := d) (L := L) p i ∅ (fun σ => U σ x)) /
      (Fintype.card (Torus d L) : ℝ) = _
  rw [hsum]

public theorem SROddMean : Parisi.SROddMeanStatement := by
  intro p d L i hfin n U V a hU hV hle
  obtain ⟨q, hq0, _, hqE⟩ := hfin n
  rw [mean_expect_eq p i q hqE U hU, mean_expect_eq p i q hqE V hV]
  have key : (∑ z, q z * ∑ x, U (sRFill z) x) ≤
      a * ∑ z, q z * ∑ x, V (sRFill z) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    calc q z * ∑ x, U (sRFill z) x ≤ q z * (a * ∑ x, V (sRFill z) x) :=
          mul_le_mul_of_nonneg_left (hle (sRFill z)) (hq0 z)
      _ = a * (q z * ∑ x, V (sRFill z) x) := by ring
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Parisi.SwapRemainder.Proofs
