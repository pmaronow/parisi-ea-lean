module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma leafMeasure_measurable (d : Parisi.Dim) (L : Parisi.Side) :
    Measurable fun e : Parisi.Spatial.Env d L => e.2.1.toMeasure := by
  have h : Measurable fun e : Parisi.Spatial.Env d L => e.2.1 :=
    measurable_fst.comp measurable_snd
  exact measurable_subtype_coe.comp h

private lemma base_apply_eq (d : Parisi.Dim) (L : Parisi.Side) (e : Parisi.Spatial.Env d L)
    (s : Set (Parisi.ST.Ip.Label d L)) (hs : MeasurableSet s) :
    Parisi.ST.Ip.base e s = ∫⁻ x, Measure.count (Prod.mk x ⁻¹' s) ∂e.2.1.toMeasure := by
  unfold Parisi.ST.Ip.base
  exact Measure.prod_apply hs

private lemma base_apply_measurable (d : Parisi.Dim) (L : Parisi.Side)
    (s : Set (Parisi.ST.Ip.Label d L)) (hs : MeasurableSet s) :
    Measurable fun e : Parisi.Spatial.Env d L => Parisi.ST.Ip.base e s := by
  have hf : Measurable fun x : Parisi.Spatial.Leaves d => Measure.count (Prod.mk x ⁻¹' s) :=
    measurable_measure_prodMk_left hs
  have hg : Measurable fun μ : Measure (Parisi.Spatial.Leaves d) =>
      ∫⁻ x, Measure.count (Prod.mk x ⁻¹' s) ∂μ :=
    Measure.measurable_lintegral hf
  have hfun : (fun e : Parisi.Spatial.Env d L => Parisi.ST.Ip.base e s) =
      (fun μ : Measure (Parisi.Spatial.Leaves d) =>∫⁻ x, Measure.count (Prod.mk x ⁻¹' s) ∂μ) ∘
        (fun e : Parisi.Spatial.Env d L => e.2.1.toMeasure) :=
    funext fun e => base_apply_eq d L e s hs
  rw [hfun]
  exact hg.comp (leafMeasure_measurable d L)

private lemma base_univ_eq (d : Parisi.Dim) (L : Parisi.Side) (e : Parisi.Spatial.Env d L) :
    Parisi.ST.Ip.base e Set.univ = Fintype.card (Parisi.ST.X d L) := by
  unfold Parisi.ST.Ip.base
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, Measure.count_univ,
    ENat.card_eq_coe_fintype_card]
  simp

public theorem StIpBaseKernel : Parisi.StIpBaseKernelStatement := by
  intro d L
  refine ⟨?_, fun e => base_univ_eq d L e⟩
  exact Measure.measurable_of_measurable_coe _ fun s hs => base_apply_measurable d L s hs

end Parisi.SingleTransfer.Proofs
