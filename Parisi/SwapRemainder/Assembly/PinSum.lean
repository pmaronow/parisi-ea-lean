module
public import Parisi.SwapRemainder.Statements.PinSum
public import Parisi.SwapRemainder.Assembly.Signed

public section
noncomputable section
namespace Parisi
open Spatial

theorem sRPinDecay_of_square (hsq : SRPinSquareStatement) (hrt : SRPinRootStatement) :
    SRPinDecayStatement := by
  intro p c D J d L i law weights B m n k hreg
  have h := hsq p c D J d L i law weights B m n k hreg
  have hw : 0 ≤ pinWeight c B.card J m n k :=
    le_trans (MeasureTheory.integral_nonneg fun _ =>
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (h 0)
  exact hrt (Torus d L) _ m _ hreg.2.1 hw (min_le_left _ _) h

theorem sRPinSum_of_uniform (hreg : SRPinRegimeStatement) (hword : SRPinWordStatement)
    (hrad : SRPinRadiusStatement) (hdec : SRPinDecayStatement)
    (hmul : SRPinMultiplyStatement) (hcomp : SRPinCompareStatement) : SRPinSumStatement := by
  intro p C c D A J d L i hC hA hJ hc he law weights single N m n v R b s B F hor
  have extd := hor.2.2.1
  have hj := hreg d A J m B.card n (Nat.le_of_succ_le hA) extd.1
  have hmajor := (weights B m n hj).2.2
  have hh := sRHeight p d L i m
  let G := 2 * (A:ℝ)^2
  have h := hcomp d m D G (eta d * hMoment p d L i m)
    (pinTail p i B n m N F b s) (sRSeriesTerm c B.card J m n)
    (mul_nonneg he hh) (fun k => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    hmajor.1 hmajor.2
  rw [← mul_assoc (budget d (D+G) m)] at h
  apply h
  intro k
  rw [← mul_assoc (budget d G m)]
  exact hmul C c d A J m B.card n k R _ _ _ hC he hh (Real.sqrt_nonneg _)
    (single N m n v R b s B F hor k)
    (hword C A J hC hA hJ hc m n k extd.1.2.1 extd.1.2.2.2.2.1)
    (hrad d A m B.card n v R extd) (hdec p c D J d L i law.1 weights B m n k hj)

end Parisi
