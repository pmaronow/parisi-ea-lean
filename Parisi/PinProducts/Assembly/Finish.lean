module
public import Parisi.PinProducts.Statements.Finish

public section
noncomputable section
open MeasureTheory Filter
namespace Parisi
open Spatial

theorem PPModified_of_identity (idn : PPIdentityStatement)
    (coef : Contracts.PinCoefficientsStatement) (char : PPCharStatement)
    (ord : PPOrdersStatement) (cancel : PPCancelStatement) (budget : PPBudgetStatement) :
    PPModifiedStatement := by
  intro p
  obtain ⟨K, hK, sel⟩ := idn p
  obtain ⟨A, hA, cmp⟩ := coef p
  refine ⟨A + K, add_pos hA hK, ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp 1)
  filter_upwards [cmp, eventually_ge_atTop (⟨n+1, Nat.succ_pos n⟩ : Dim)] with d hd hdn
  have D : 1 ≤ Real.log d.val := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast d.property)).mpr
    exact hn.le.trans (Nat.cast_le.mpr (Nat.le_trans (Nat.le_succ n) hdn))
  refine ⟨D, ?_⟩
  intro L B hb k S T last hB
  obtain ⟨w, R, pos, cost, iw, fourth, norm, eq⟩ := sel d D L B k S T last hB
  have h := hd L B hb (PP.test B last) (PP.index B (PP.total S)) (PP.weight p d w)
    (fun σ => (char d L last σ).2 B) (ord d L B k S T hB).2.1 iw fourth
  exact (cancel k R _ _ _ _ _ pos (eq .auxiliary).2 (eq .original).2 h.2).trans
    (budget A K _ B.card _ _ _ hA hK D cost norm)

theorem PPFull_of_modified (modif : PPModifiedStatement) (remove : Contracts.PinRemovalStatement)
    (ord : PPOrdersStatement) (obs : PPObservablesStatement) (useR : PPRemovalUseStatement)
    (cost : PPRestoreCostStatement) (fit : PPFitStatement) : Contracts.PinProductsStatement := by
  intro p
  obtain ⟨H, hH, rem⟩ := remove
  obtain ⟨C, hC, cmp⟩ := modif p
  refine ⟨C + 4*H, add_pos hC (mul_pos (by norm_num) hH), ?_⟩
  filter_upwards [cmp] with d hd
  intro L B hb k S T last hB _
  obtain ⟨test, first, env⟩ := obs.2.2 d L k T last
  obtain ⟨orig, aux⟩ := useR p d L H B k (PP.chars T last) (rem p d L)
    test (first 0) env
  have init := hd.2 L B hb k S T last hB
  rw [← orig] at init
  let m := ∑ j, (T j).card
  have cost' := cost H _ B.card k m hH hd.1 (ord d L B k S T hB).1
  have hn : 0 ≤ Real.log d.val := zero_le_one.trans hd.1
  have hb0 : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hx : 0 ≤ PP.size B.card m (Real.log d.val) :=
    add_nonneg (pow_nonneg hb0 _) (mul_nonneg
      (add_nonneg (pow_nonneg hb0 _) (Nat.cast_nonneg _)) hn)
  have out := fit C H _ _ _ _ _ hC hH hx init (aux.trans cost')
  have hm : (m : ℝ) = ∑ j, ((T j).card : ℝ) := Nat.cast_sum _ _
  rw [PP.size, hm] at out
  exact out

theorem PPFinish_of_bounds (char : PPCharStatement) (ord : PPOrdersStatement)
    (obs : PPObservablesStatement) (cancel : PPCancelStatement) (budget : PPBudgetStatement)
    (useR : PPRemovalUseStatement) (cost : PPRestoreCostStatement) (fit : PPFitStatement) :
    PPFinishStatement := by
  intro idn coef remove
  exact PPFull_of_modified (PPModified_of_identity idn coef char ord cancel budget)
    remove ord obs useR cost fit

end Parisi
