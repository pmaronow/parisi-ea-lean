module
public import Parisi.ColumnSwap.Statements.Exchange

public section
namespace Parisi
open Spatial ColumnSwap

theorem csProd_first {d : Dim} {L : Side} {n : ℕ} {F G : Field d L}
    (hF : FieldFirst n F) (hG : FieldFirst n G) : FieldFirst n (prodField F G) := by
  intro x σ τ h
  exact congrArg₂ (· * ·) (hF x σ τ h) (hG x σ τ h)

theorem csSplit_of_point (point : csPointStatement) (form : csFormBoundStatement)
    (mat : csFirstMatrixStatement) (node : csFirstNodeStatement)
    (inter : csFirstInteractionStatement) (change : csChangeSlotsStatement)
    (comb : csCombinationSlotsStatement) (res : csRestSlotsStatement) (lin : csLinearStatement)
    (list : csListEvalStatement) : csSplitStatement := by
  intro p i d L n law N m v R b s l hN hl
  obtain ⟨_, _, _, _, _, _, ok, _, _, anti, _⟩ := hN
  have kids : ∀ a ∈ l, a.2.OK (b+b+s) n N.width (localRad m R) := fun a h => (hl.2 a h).1
  have hcomb := comb node l _ n _ _ kids
  have hw := res form mat N l _ b s n v (2*R) ok hcomb
  refine ⟨hw, ?_⟩
  intro B F hF
  have hX : ∀ y, FieldFirst n (exchRow N F b s y) := by
    intro y x σ τ h
    have hf := inter N _ n v (2*R) ok F hF x y
    have hs : ∀ a < n, turn b s y σ a = turn b s y τ a := by
      intro a ha
      unfold turn
      rw [h a ha]
    exact congrArg₂ (· - ·) (hf σ τ h) (hf _ _ hs)
  have hG := (change form mat N _ b s n v (2*R) ok F hF).1
  rw [← list node comb law B F l _ _ _ hF kids]
  exact lin law B _ _ _ _ (exchRow N F b s) (csProd_first hF (node _ _ _ _ _ ok))
    (csProd_first hF hcomb) hG (csProd_first hF hw) hX (point N l F b s anti)

theorem csOscBound_of_row (form : csFormBoundStatement) (mat : csFirstMatrixStatement)
    (change : csChangeSlotsStatement) (row : csRowOscStatement) (lift : csOscMeanStatement) :
    csOscBoundStatement := by
  intro p i d L n law col N m v R b s hN F hF
  obtain ⟨_, _, _, hs, _, _, ok, hend, hj, _, small⟩ := hN
  have small' : smallSite d v (len N.chain) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hj.le)
      (Nat.cast_nonneg v)).trans small
  have cols := col N.chain b s n v (2*R) hs hend ok.1
    ((Nat.le_add_right _ _).trans ok.2.2.2) small'
  have input := (form n (2*R) N.input ok.2.1.1).2.1
  obtain ⟨ha, hb⟩ := change form mat N _ b s n v (2*R) ok F hF
  exact lift law F _ s _ (cols (fun _ _ => true)).2.1 ha hb hF
    (row N F b s _ (fun σ => (cols σ).2) (fun σ z => (input σ z).trans ok.2.1.2))

end Parisi
