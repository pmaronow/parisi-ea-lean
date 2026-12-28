module
public import Parisi.Regression.Statements.Fluctuation

namespace Parisi.Regression.Proofs

open MeasureTheory

private theorem transfer_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (G : X → Y) (Q : Measure Y) (hG : Measurable G) (hQ : μ.map G = Q)
    (g : Y → ℝ) (hg : Measurable g) :
    ∫ x, g (G x) ∂μ = ∫ y, g y ∂Q := by
  subst hQ
  exact (integral_map hG.aemeasurable hg.aestronglyMeasurable).symm

private theorem transfer_integrable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (G : X → Y) (Q : Measure Y) (hG : Measurable G) (hQ : μ.map G = Q)
    (g : Y → ℝ) (hg : Measurable g) (hi : Integrable g Q) :
    Integrable (fun x => g (G x)) μ := by
  subst hQ
  exact (integrable_map_measure hg.aestronglyMeasurable hG.aemeasurable).mp hi

public theorem RegPullSquare : Parisi.RegPullSquareStatement := by
  intro p C s P hG f hf hi hsq hb
  have hm : ∀ a, Measurable (regGauge (V := s.U) a) := fun a => (hG a).1
  have hP : ∀ a, (regLaw p s).map (regGauge (V := s.U) a) = P.toMeasure := fun a => (hG a).2
  have hc : regCenter p s = ∫ y, f y ∂P.toMeasure :=
    transfer_integral (regLaw p s) (regGauge (V := s.U) 0) P.toMeasure (hm 0) (hP 0) f hf
  have hmean : ∀ a, ∫ x, regM p s a x ∂regLaw p s = ∫ y, f y ∂P.toMeasure := fun a =>
    transfer_integral (regLaw p s) (regGauge (V := s.U) a) P.toMeasure (hm a) (hP a) f hf
  have hmeas : Measurable (fun y => (f y - ∫ z, f z ∂P.toMeasure) ^ 2) :=
    (hf.sub measurable_const).pow_const 2
  unfold regFluctuation
  intro a
  have hcen : ∀ x, regM p s a x - regCenter p s =
      f (regGauge (V := s.U) a x) - ∫ y, f y ∂P.toMeasure := fun x =>
    congrArg (fun t => regM p s a x - t) hc
  have heq : (fun x => (regM p s a x - regCenter p s) ^ 2) =
      fun x => (f (regGauge (V := s.U) a x) - ∫ y, f y ∂P.toMeasure) ^ 2 :=
    funext fun x => by rw [hcen x]
  have hint : Integrable (fun x => (regM p s a x - regCenter p s) ^ 2) (regLaw p s) := by
    rw [heq]
    exact transfer_integrable (regLaw p s) (regGauge (V := s.U) a) P.toMeasure (hm a) (hP a)
      (fun y => (f y - ∫ z, f z ∂P.toMeasure) ^ 2) hmeas hsq
  refine ⟨?_, (hmean a).trans hc.symm, hint, ?_⟩
  · exact transfer_integrable (regLaw p s) (regGauge (V := s.U) a) P.toMeasure (hm a) (hP a)
      f hf hi
  · rw [heq]
    exact (transfer_integral (regLaw p s) (regGauge (V := s.U) a) P.toMeasure (hm a) (hP a)
      (fun y => (f y - ∫ z, f z ∂P.toMeasure) ^ 2) hmeas).trans_le hb

end Parisi.Regression.Proofs
