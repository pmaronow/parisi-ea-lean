module
public import Parisi.AuxLevel.Statements.Regularity

@[expose] public section
open MeasureTheory
namespace Parisi
open Spatial

theorem alLip_of_tilt (hb : ALStartLipStatement) (hp : ALTiltParamStatement)
    (hd : ALTiltDomStatement) (hj : ALJointStatement) (hf : ALTiltFiniteStatement)
    (hs : ALTiltLipStatement) : ALLipStatement := by
  intro hm d L n hn
  induction n with
  | zero => exact hb d L
  | succ n ih =>
    have hl := ih (Nat.le_of_succ_le hn)
    have ha := (hp d n hn).1
    refine hs d L n hl ha (fun H => hf d L _ _ ?_ (hd hm d L n hl _ H ha))
    exact (hj d L n hl).comp (continuous_const.prodMk continuous_id)

theorem alNextBounds_of_derivatives (hd : ALDenDiffStatement) (hn : ALNumDiffStatement)
    (hr : ALTiltRatiosStatement) (hg : ALLogGradientStatement) (hh : ALLogHessianStatement)
    (hb : ALRatioBoundStatement) : ALNextBoundsStatement := by
  intro d L n a f ha ha' hf hf' h hdom hfin
  have hz := hd d L n a f ha ha' hf h hdom hfin
  have ht := hn d L n a f ha ha' hf h hdom hfin
  obtain ⟨hT, hU⟩ := hr d L n a f ha ha' hf h hfin
  have h1 := hg d L a f ha hf' hfin hz
  have h2 := hh d L a f hf' hfin hz ht h1
  have H := fun i j x => hb n a _ _ _ _ ha ha' (hfin x).2 (hT i x) (hT j x) (hU i j x)
  constructor
  · intro i x
    rw [h1]
    exact (H i i x).1
  · intro i j x
    rw [h2, h1, h1]
    exact (H i j x).2

theorem alBaseBounds_of_terminal (hg : ALBaseFirstStatement) (hh : ALBaseSecondStatement) :
    ALBaseBoundsStatement := by
  intro d L H hc
  have h := hg d L H hc
  constructor
  · intro i x
    rw [(h i x).1]
    exact (h i x).2
  · simpa only [Nat.cast_zero, zero_add, mul_one] using hh d L H hc h

theorem alBackwardBounds_of_next (hl : ALLipStatement) (hp : ALTiltParamStatement)
    (hd : ALTiltDomStatement) (hf : ALTiltFiniteStatement) (hb : ALBaseBoundsStatement)
    (hs : ALNextBoundsStatement) : ALBackwardBoundsStatement := by
  intro hm d L H hc n hn
  induction n with
  | zero => exact hb d L H (hc 0 (Nat.zero_le _))
  | succ n ih =>
    have hn' := Nat.le_of_succ_le hn
    obtain ⟨ha, ha'⟩ := hp d n hn
    have hdom := hd hm d L n (hl hm d L n hn') _ H ha
    have hfin := hf d L _ _ (hc n hn').continuous hdom
    have he : backward H 1 (n+1) = alNext (alTiltParam d n) (backward H 1 n) := by
      funext x
      simp only [backward, alNext, alZ, alW, alTiltParam, one_mul]
      rfl
    rw [he]
    exact hs d L n _ _ ha ha' (hc n hn') (he ▸ hc (n+1) hn) (ih hn') hdom hfin

theorem alRegular_of_bounds (hl : ALLipStatement) (hj : ALJointStatement)
    (hb : ALBackwardBoundsStatement) (hi : ALInputBoundsStatement) (hw : ALPathGrowthStatement)
    (hg : ALGradMeasStatement) (hh : ALHessMeasStatement) (ht : ALPairMeasStatement)
    (hu : ALHessBoundStatement) : ALRegularStatement := by
  intro hm p d L hp
  have hc : alContinuous d L := fun n hn => hj d L n (hl hm d L n hn)
  have hg' := hg p d L hc
  have hgm : ∀ k ≤ depth d, ∀ i, Measurable (fun z : ALInput d L => levelGradient p z k i) := by
    intro k hk i
    have hx : Measurable (fun z : ALInput d L => pathAt (pathPart z) k) := by
      unfold pathAt pathPart
      refine Measurable.of_eval fun x => measurable_const.mul (Finset.measurable_fun_sum _ ?_)
      intro i _
      by_cases h : i.val < k
      · simp only [ite_eq_left h]
        exact measurable_pi_apply _
      · simp only [ite_eq_right h]
        exact measurable_const
    exact (hg' k hk i).comp (measurable_id.prodMk hx)
  refine ⟨hw p d L (hi p d L) (hl hm d L), hgm, hh p d L hp hg', ?_, hu p d L hp (hb hm d L)⟩
  intro k hk i j
  exact (ht p d L hc k hk i j).sub ((hgm k hk i).mul (hgm k hk j))

end Parisi
