module
public import Parisi.ColumnSwap.Statements.Reduction
public import Parisi.ColumnSwap.Assembly.Laws

public section
namespace Parisi
open Spatial ColumnSwap

theorem csPairError_of_rms (cs : csJointCSStatement) (bound : csRmsBoundStatement) :
    csPairErrorStatement := by
  intro p i d L n law F W a hF hW ha hw
  rw [mul_comm a]
  exact (cs law F W hF hW).trans (mul_le_mul_of_nonneg_left (bound law W a hW ha hw)
    (Real.sqrt_nonneg _))

theorem csAbsMean_of_pair (pair : csPairErrorStatement) (bound : csRmsBoundStatement) :
    csAbsMeanStatement := by
  intro p i d L n law W a hW ha hw
  let O : Field d L := fun _ _ => 1
  let G : Field d L := fun σ x => |W σ x|
  have ho : FieldFirst n O := fun _ _ _ _ => rfl
  have hg : FieldFirst n G := fun x σ τ h => congrArg abs (hW x σ τ h)
  have hsq : boundedSq a G := by
    intro σ
    simpa only [G, sizeSq, sq_abs] using hw σ
  have h1 : rms p i O ≤ 1 := bound law O 1 ho zero_le_one (by
    intro σ
    simp [O, sizeSq])
  have h := (pair law O G a ho hg ha hsq).trans (mul_le_of_le_one_right ha h1)
  have he : prodField O G = G := by
    funext σ x
    exact one_mul _
  unfold evalErr at h
  rw [he] at h
  exact (le_abs_self _).trans h

theorem csPinError_of_compare (form : csFormBoundStatement) (compareAvg : csCompareStatement)
    (lift : csAbsMeanStatement) : csPinErrorStatement := by
  intro p i d L n A D law upper B F W m R a hreg hF hW ha hw
  have h := form n R F hF.1
  have hpos : 0 ≤ budget d D m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (compareAvg law B F.value W (budget d D m) h.2.2 hW
    (fun σ x => (h.2.1 σ x).trans hF.2) ?_).trans
      (mul_le_mul_of_nonneg_left (lift law W a hW ha hw) hpos)
  intro x
  have hcard : (shiftPins x B).card = B.card :=
    Finset.card_image_of_injective _ (fun _ _ hxy => add_left_cancel hxy)
  have hr : regime d A m (shiftPins x B).card n := hcard.symm ▸ hreg
  exact upper i (shiftPins x B) m n hr _ (fun σ τ he => congrArg abs (hW x σ τ he))
    (fun _ => abs_nonneg _)

theorem csOriginError_of_average (form : csFormBoundStatement) (mat : csFirstMatrixStatement)
    (slots : csChangeSlotsStatement) (origin : csAtOriginStatement)
    (estimate : csAverageErrorStatement) : csOriginErrorStatement := by
  intro p i d L n hd ha law N A m v R b s B F U h hc
  have hu := (form _ _ U hc.1).2.2
  have hf := (form _ _ F h.2.2.2.1.1).2.2
  have hg := (slots form mat _ _ b s _ _ _ h.1.2.2.2.2.2.2.1 F.value hf).1
  rw [← origin hd ha i B n U.value hu (csForm_covariant U)]
  exact estimate law B _ U.value _ _ hg hu hc.2.2.2

theorem csListPin_of_nodes (pin : csPinnedNodeStatement) : csListPinStatement := by
  intro p d L hd hs ha i B F l r n v R S hf kids
  unfold evalList
  exact congrArg List.sum (List.map_congr_left (fun a h =>
    congrArg (fun z => a.1 * z) (pin hd hs ha i B F a.2 r n v R S hf (kids a h))))

theorem csShortFacts_of_split (shorten : csShortenStatement) (lawsOf : csLawsStatement)
    (splitEq : csSplitStatement) (oscBound : csOscBoundStatement) (pair : csPairErrorStatement) :
    csShortFactsStatement := by
  intro p d L hd hs hc ha col N m n v R b s hn
  obtain ⟨l, hl, hw⟩ := shorten hd hs hc N m n v R b s hn
  refine ⟨⟨l, [], ⟨0, []⟩⟩, ⟨rfl, hl.1, ?_⟩, ?_⟩
  · intro a h
    have hk := hl.2 a h
    exact ⟨hk.1, hk.2.1, hk.2.2.1⟩
  intro i F hf
  have law := lawsOf ha i n
  obtain ⟨hfirst, heq⟩ := splitEq law N m v R b s l hn hl
  have h₁ := oscBound law col N m v R b s hn F hf
  have h₂ := pair law F _ _ hf hfirst (by unfold err shortSize; positivity) hw
  have hh := heq ∅ F hf
  have hnode : atNode p i ∅ F = fun T : Node d L => T.eval p i F := by
    funext T
    simp only [atNode, avg, shiftPins, Finset.image_empty, Node.eval, pairing, result]
  rw [hnode] at hh
  change |2 * N.eval p i F - exchange p i ∅ N F b s -
    evalList l (fun T => T.eval p i F)| ≤ _
  rw [hh]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem csPinEval_of_split (lawsOf : csLawsStatement) (form : csFormBoundStatement)
    (pin : csPinnedNodeStatement) (plist : csListPinStatement) (splitEq : csSplitStatement)
    (correction : csOriginErrorStatement) (pair : csPinErrorStatement) :
    csPinEvalStatement := by
  intro p d L A D hd hs ha upper N m n v R b s B F l U h hl hw hu i
  have law := lawsOf ha i n
  obtain ⟨hfirst, heq⟩ := splitEq law N m v R b s l h.1 hl
  have hF := h.2.2.2.1
  have ok := h.1.2.2.2.2.2.2.1
  have he := heq B F.value (form n R F hF.1).2.2
  rw [pin hd hs ha i B F N _ n v _ R hF.1 ok,
      plist hd hs ha i B F l (b+b+s) n N.width (localRad m R) R hF.1
        (fun a hmem => (hl.2 a hmem).1)] at he
  have h₁ := correction hd ha law N A m v R b s B F U h hu
  have h₂ := pair law upper B F _ m R _ h.2.2.1.1 hF hfirst
    (by unfold err shortSize; positivity) hw
  have hadd := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [add_mul, one_mul]
  let q := expect p i B (fun σ => U.value σ 0) / d.val
  have hpin : (Expansion.mk l [] U).pinnedAt p i B F =
      evalList l (fun T => T.pin p i B F) + q := by
    simp [Expansion.pinnedAt, evalList, q]
  rw [hpin, sub_add_eq_sub_sub, he, add_sub_right_comm]
  exact hadd

theorem csShortPinFacts_of_eval (shorten : csShortenStatement) (corr : csCorrectionStatement)
    (estimate : csPinEvalStatement) (logCost : csLogCostStatement) (absorb : csBudgetStatement) :
    csShortPinFactsStatement := by
  intro p d L A D hD hd hsc hc hs ha upper N m n v R b s B F h
  obtain ⟨l, hl, hw⟩ := shorten hd hsc hc N m n v R b s h.1
  obtain ⟨U, hu⟩ := corr hd hc N A m n v R b s B F h
  refine ⟨⟨l, [], U⟩, ⟨rfl, hl.1, ?_⟩, ?_, hu.1, hu.2.1, hu.2.2.1, ?_⟩
  · intro a hm
    have hk := hl.2 a hm
    exact ⟨hk.1, hk.2.1, hk.2.2.1⟩
  · intro a hm
    exact (hl.2 a hm).2.2.2 h.2.2.2.2.2.2
  intro i
  refine (estimate hd hs ha upper N m n v R b s B F l U h hl hw hu i).trans ?_
  unfold err
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (absorb logCost d A m B.card n v R D hD h.2.2.1)
    (Real.sqrt_nonneg _)

end Parisi
