module
public import Parisi.ComparisonRecursion.Statements.Positive

open Parisi Parisi.Spatial

namespace Parisi.ComparisonRecursion.Proofs

private theorem cr_gSum_nonneg {p : Parameters} {d : Dim} {L : Side}
    (hb : CRBase p d L) : 0 ≤ gSum p d L := by
  unfold gSum
  exact add_nonneg (hb.grad .original) (hb.grad .auxiliary)

private theorem cr_discrepancy_nonneg {p : Parameters} {d : Dim} {L : Side}
    {B : Finset (Torus d L)} (hb : CRBase p d L) (n v R : ℕ) :
    0 ≤ discrepancy p B n v R := by
  have hs : discrepancyFacts p B := (hb.sup B).1
  exact (hs n v R).2.1

private theorem cr_charge_nonneg (p : Parameters) (d : Dim) (L : Side)
    (B : Finset (Torus d L)) (hb : CRBase p d L) (he : 0 ≤ eta d)
    (c : ℕ) (K : ℝ) (m n v R : ℕ) :
    0 ≤ crCharge p B c K (eta d) m n v R := by
  unfold crCharge
  have hg : 0 ≤ eta d * gSum p d L := mul_nonneg he (cr_gSum_nonneg hb)
  have hH : 0 ≤ crH d K m := by
    unfold crH
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hD : 0 ≤ discrepancy p B (enlarge c m n) (enlarge c m v) (growRadius c m R)
      / (d.val : ℝ) :=
    div_nonneg (cr_discrepancy_nonneg hb _ _ _) (Nat.cast_nonneg _)
  linarith

public theorem CRRaise : Parisi.CRRaiseStatement := by
  intro hfit p d L B c K m n v R a hb hnum ha
  have hm : 4 ≤ m := hnum.range.1
  have hfit1 : crCharge p B c K (eta d) m n v R ≤
      crCharge p B (c+1) K (eta d) m n v R :=
    (hfit p d L B c K m n v R hb hm hnum.etaB.1 hnum.etaB.2).1
  have hY : 0 ≤ crCharge p B (c+1) K (eta d) m n v R :=
    cr_charge_nonneg p d L B hb hnum.etaB.1 (c+1) K m n v R
  have h16 : (16 : ℝ) ≤ budget d K m := hnum.base
  have h1 : (1 : ℝ) ≤ budget d K m := by linarith
  have hpow : budget d K m ^ 3 ≤ budget d K m ^ 10 :=
    pow_le_pow_right₀ h1 (by norm_num)
  have h3 : 0 ≤ budget d K m ^ 3 := pow_nonneg (by linarith) 3
  calc a ≤ budget d K m ^ 3 * crCharge p B c K (eta d) m n v R := ha
    _ ≤ budget d K m ^ 3 * crCharge p B (c+1) K (eta d) m n v R :=
        mul_le_mul_of_nonneg_left hfit1 h3
    _ ≤ budget d K m ^ 10 * crCharge p B (c+1) K (eta d) m n v R :=
        mul_le_mul_of_nonneg_right hpow hY

end Parisi.ComparisonRecursion.Proofs
