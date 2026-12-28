module
public import Parisi.WeightedInterpolation.Statements.Product
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.WeightedInterpolation
open Parisi.Contracts

theorem fieldIntegral_of_gaussian (gaussian : GaussianStatement) : FieldIntegralStatement := by
  intro I m U i
  have hm : Measurable (Local.lin (U i)) := by unfold Local.lin; fun_prop
  have hi : Integrable id ((normal m).map (Local.lin (U i))) := by
    rw [(gaussian.2.2.2.1 (Fin (m+1)) (U i) (U i)).1]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact hi.comp_measurable hm

theorem budgetIntegral_of_field (fields : FieldIntegralStatement) : BudgetIntegralStatement := by
  intro I _ m U V
  have hU := integrable_finsetSum Finset.univ fun i _ => (fields I m U i).abs
  have hV := integrable_finsetSum Finset.univ fun i _ => (fields I m V i).abs
  exact (hU.comp_fst (normal m)).add (hV.comp_snd (normal m))

theorem productIntegral_of_bounds (hb : BudgetIntegralStatement) (h : SampleBoundStatement)
    (hc : SampleContinuousStatement) (hk : GibbsCostStatement) : ProductIntegralStatement := by
  intro I _ w hw m U V s t
  obtain ⟨_, hL, hR, hM, _⟩ := hc I w hw m U V s t
  have hi := hb I m U V
  refine ⟨hi.mono' hL.aestronglyMeasurable ?_, hi.mono' hR.aestronglyMeasurable ?_, ?_⟩
  · exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (h I w hw m U V s t z).1
  · exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (h I w hw m U V s t z).2.1
  · intro M
    refine (integrable_const (2 * sizeBound M)).mono' (hM M).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact (hk I w hw (mix U V s t z)).1 M

theorem productInsertion_of_slices (hi : ProductIntegralStatement) (h : InsertionStatement) :
    ProductInsertionStatement := by
  intro I _ w hw m U V s t hs ht
  obtain ⟨hL, hR, hM⟩ := hi I w hw m U V s t
  constructor
  · rw [integral_prod_symm _ hL, integral_prod_symm _ (hM (gram U)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have eq := (h I w hw (fun i => t * field V y i) m U s hs).2.2
    simp only [tilt, add_comm (t * _)] at eq
    exact eq
  · rw [integral_prod _ hR, integral_prod _ (hM (gram V)), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x =>
      (h I w hw (fun i => s * field U x i) m V t ht).2.2)

end Parisi.WeightedInterpolation
