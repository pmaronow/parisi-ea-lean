module
public import Parisi.GrowingComparison.Statements.High

public section
namespace Parisi
open Spatial

theorem gcDelete_of_row (rowId : gcRowIdentityStatement) (trunc : gcTruncateStatement)
    (size : gcRowSizeStatement) : gcDeleteStatement := by
  intro p d L spec B σ
  rw [rowId d L σ]
  refine (trunc d L (gcRow d L) B σ).trans ?_
  rw [mul_left_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (size p d L spec) (Nat.cast_nonneg _)

theorem gcSquare_nonneg {p : Parameters} {d : Dim} {L : Side}
    (law : GcExpectation p d L) (i : System) (B : Finset (Torus d L)) (F : Test d L)
    (h : First 2 F) : 0 ≤ expect p i B (gcSquare F) := by
  exact (law.const i B 0).symm.le.trans
    (law.mono i B (fun _ => 0) (gcSquare F) (fun _ _ _ => rfl)
      (fun σ τ hστ => congrArg (fun x : ℝ => x ^ 2) (h σ τ hστ)) (fun σ => sq_nonneg _))

theorem gcHighTransfer_of_delete (del : gcDeleteStatement) (ext : gcExteriorStatement)
    (fields : gcFieldsStatement) (cost : gcExteriorCostStatement) (restore : gcRestoreStatement)
    (arith : gcSquareCostStatement) (floorCost : gcFloorCostStatement) :
    gcHighTransferStatement := by
  intro p d L B U K m law spec unitNe pins hd hm hK hP hr i
  have hH := (fields d L).2.2
  have elig := ext d L B
  have paid := cost p d L i B U _ (pins i) unitNe elig
  have step := fun A => restore p d L law i A (gcH d L) (gcOut B) _
    (fun σ τ h => congrArg (fun x : ℝ => x ^ 2) (hH σ τ h)) elig.1 (del p d L spec B)
  have pos : 0 ≤ pinCost U B.card 2 0 := (Real.exp_pos _).le
  have nonneg : 0 ≤ (B.card : ℝ) * rho d L :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have err := floorCost d m K hd hm hK
  constructor
  · exact arith _ _ _ _ _ _ _ _ (gcSquare_nonneg law i ∅ _ hH) pos hP nonneg hr err
      (step B).1 paid.1 (step ∅).2
  · exact arith _ _ _ _ _ _ _ _ (gcSquare_nonneg law i B _ hH) pos hP nonneg hr err
      (step ∅).1 paid.2 (step B).2

end Parisi
