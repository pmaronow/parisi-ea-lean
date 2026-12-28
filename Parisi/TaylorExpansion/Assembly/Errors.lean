module
public import Parisi.TaylorExpansion.Statements.Errors
import Mathlib.Tactic.Abel

public section
namespace Parisi
open Spatial

theorem tayPinError_of_signed_mean (columnSum : TayColumnSumStatement)
    (signedMean : TaySignedMeanStatement) (first : TayMissFirstStatement)
    (restore : TayRestoreStatement) (correct : TayCorrectMeanStatement) :
    TayPinErrorStatement := by
  intro p d L slots hl stat D A i ht N m n v R b s B F P U W a ho he hp hP hu hU
  have hn : n ≤ n+4*m := Nat.le_add_right _ _
  have hF := slots.1 F n R ho.2.2.2.1.1
  have hM := slots.2.2 N _ n v (2*R) ho.1.2.2.2.2.2.2.1 F.value hF
  have hQ := slots.1 P _ _ hp
  have hcol := fun x y => columnSum p d L hl i B m n N F P b s x y W
    ho.1.2.2.2.1 (hM x y) hQ he hP
  have hb := ht N m n v R b s B F ho
  have hS := signedMean d L n (taySigned p i B n m N F b s) (tayColumnSum p i B N F P b s)
    hcol _ hb.1 hb.2
  obtain ⟨hone, hall⟩ := first d L B N F P b s n _ hn hM hQ
  have hM' : ∀ x y, First (n+4*m) (interaction N F.value x y) :=
    fun x y σ τ e => hM x y σ τ fun j hj => e j (lt_of_lt_of_le hj hn)
  rw [restore p d L hl i B N F P b s _ hone hM' hQ] at hS
  have hT := correct p d L slots hl stat i B _ _ _ U a hall hu hU
  rw [abs_sub_comm]
  refine le_trans ?_ (add_le_add hS hT)
  have combine (q e z u : ℝ) :
      |q + u - e| ≤ |q - e + z| + |z - u| := by
    rw [show q + u - e = (q - e + z) - (z-u) by abel]
    exact abs_sub _ _
  exact combine _ _ _ _

end Parisi
