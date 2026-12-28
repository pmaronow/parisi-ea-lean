module
public import Parisi.SingleTransfer.Statements.Orbit

public section
open MeasureTheory
namespace Parisi
open Spatial Local Parisi.ST

theorem StGaugeStep_of_mean (reg : StRegularDataStatement) (basic : StGaugeBasicStatement)
    (grad : StGaugeGradStatement) (jensen : StMeanGradStatement)
    (intB : StGaugeIntegralStatement) (intF : StGaugeMeanStatement) : StGaugeStepStatement := by
  intro gauge p d L hp hst Z f b hz hr
  obtain ⟨hm, hs, _⟩ := reg hr
  obtain ⟨huse, hb, hi, hB⟩ := basic hz hr.1 hs
  refine ⟨huse, hb, hi, hB, ?_, intB gauge b hs, intF p hp hst f hm hr.1⟩
  have h := fun (w : W d L) (σ : X d L) =>
    jensen (Col d L) (X d L) (fun τ v => f (gaugeNoise τ v) (spinProduct τ σ))
      (fun τ => b (gaugeNoise τ w)) w (fun τ => grad hr τ w σ)
  exact ⟨fun σ => (h 0 σ).1, fun w σ => (h w σ).2⟩

theorem StSumGrad_of_sparse (idx : StShiftIndexStatement) (hitsLe : StHitCountStatement)
    (zero : StZeroColumnStatement) (shift : StShiftGradStatement)
    (sparse : StSparseSumStatement) : StSumGradStatement := by
  intro d L Z f b free use hs
  have h := fun (w : W d L) (σ : X d L) =>
    sparse (Col d L) (Torus d L) (hits Z) Z.card (fun a v => translated f a v σ)
      (fun a => b (shiftW a w)) w (hitsLe free (fun a => (idx a).2.1))
      (fun a j hj => zero use hs a (idx a).2.1 j hj w σ)
      (fun a => ⟨(shift hs a (idx a).1).1 σ, (shift hs a (idx a).1).2 w σ⟩)
  exact ⟨fun σ => (h 0 σ).1, fun w σ => (h w σ).2⟩

theorem StOrbit_of_steps (idx : StShiftIndexStatement) (free : StFreeStatement)
    (tr : StTranslateActionStatement) (law : StSignedLawStatement)
    (reg : StRegularDataStatement) (ga : StGaugeStepStatement)
    (basic : StTotalBasicStatement) (intB : StTotalIntegralStatement)
    (intF : StTotalMeanStatement) (grad : StSumGradStatement)
    (lift : StNoiseLiftStatement) : StOrbitStatement := by
  intro geo gauge p d L hp hst Z f b ha hz hr
  obtain ⟨huse, hb, hi, hB, hs, he, hmean⟩ := ga gauge p hp hst hz hr
  obtain ⟨hbt, hit, hBt⟩ := basic Z (fun a => (idx a).2.2) hb hi hB
  obtain ⟨hm, ht⟩ := intF p hp hst hb hs
  have hpres : ∀ a : Torus d L, Preserves (shiftW a) :=
    fun a => law (tr geo p a (idx a).1 (idx a).2.2).1
  refine ⟨total (gauged f), totalB Z (gaugeB b), hbt, hm, hit,
    lift (grad (free geo p Z ha) huse hs) hBt, ?_, ?_, ?_⟩
  · rw [intB Z hpres hB]
    unfold sumBound
    rw [he]
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (reg hr).2.2
  · intro s h
    rw [ht s h, hmean s h, one_mul]

end Parisi
