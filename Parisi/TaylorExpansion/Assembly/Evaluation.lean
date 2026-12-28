module
public import Parisi.TaylorExpansion.Statements.Evaluation

public section
namespace Parisi
open Spatial

theorem taySlots_of_fields (form : TayFormFirstStatement) (chain : TayChainFirstStatement) :
    TaySlotsStatement := by
  intro d L
  have hf := form d L
  have hc := chain d L hf
  refine ⟨hf, hc, ?_⟩
  intro N r n v R hN F hF x y σ τ h
  unfold interaction
  rw [show F σ x = F τ x from hF x σ τ h,
    show matrix N.chain σ false x y = matrix N.chain τ false x y from
      hc N.chain r n R hN.1 x y σ τ h,
    show N.input.value σ y = N.input.value τ y from hf _ n R hN.2.1.1 y σ τ h]

theorem tayEvaluates_of_readout (kernel : TayGKernelStatement) (conv : TayGConvStatement)
    (chain : TayChainMoveStatement) (product : TayProductMoveStatement)
    (listFirst : TayListFirstStatement) (gather : TayGatherStatement)
    (readList : TayListLinearStatement) (readBoth : TayReadoutStatement) :
    TayEvaluatesStatement := by
  intro hg p d L hs hslots hl hstat C E N r m n v R P hN hE hP heq i
  have hc := chain d L (conv d L (kernel hg d L) hs)
  have hb := readBoth p d L hl (readList p d L hl) i E (n+4*m)
    (listFirst d L hslots C E N r m n R hE)
  have hm := gather p d L hslots hl i
  have hn : n ≤ n+4*m := Nat.le_add_right _ _
  have up : ∀ F : Field d L, FieldFirst n F → FieldFirst (n+4*m) F :=
    fun _ h x σ τ a => h x σ τ (fun j hj => a j (lt_of_lt_of_le hj hn))
  constructor
  · intro F hF
    rw [hm ∅ N r n v (2*R) _ _ F P hN hF hn hP, ← heq]
    exact hb.1 F (up F hF)
  · intro B F hF hU
    obtain ⟨hf, ht⟩ := product d L hslots hc N r n v (2*R) _ _ F P hN hF hn hP
    rw [hm B N r n v (2*R) _ _ F.value P hN hF hn hP,
      hstat i B (n+4*m) _ hf ht, ← heq]
    exact hb.2 B F (up F.value hF) _ hU

end Parisi
