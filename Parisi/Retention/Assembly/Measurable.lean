module
public import Parisi.Retention.Statements.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

theorem retentionRealized_of_energy (he : retentionEnergyStatement)
    (hb : retentionBoltzmannStatement) : retentionRealizedStatement := by
  intro p V _ _
  exact (hb V).comp (he p V)

theorem retentionEnsemble_of_realized (hr : retentionRealizedStatement)
    (hm : retentionLawMapStatement) : retentionEnsembleStatement := by
  intro p V _ _
  exact hm _ _ _ (iid (Features V)) _ (hr p V)

theorem retentionFirst_of_ensemble (hi : retentionLawIntegralStatement)
    (he : retentionEnsembleStatement) (hr : retentionReplicasStatement)
    (ht : retentionTraceTestStatement) : retentionFirstStatement := by
  intro p V _ _
  unfold first mean
  refine Measurable.div (Finset.measurable_fun_sum _ fun i _ => ?_) measurable_const
  let L := fun x : Profile V × Law (Spin V) => replicas x.2
  let F := fun x : (Profile V × Law (Spin V)) × (ℕ → Spin V) =>
    u x.2 0 1 i * weighted (x.1.1 i) x.2 0 1
  have hL : Measurable L := (hr V).comp measurable_snd
  have hF : Measurable F :=
    (ht V i).comp ((measurable_fst.fst).prodMk measurable_snd)
  exact hi _ _ (profileEnsemble p) _ (he p V) (hi _ _ L F hL hF)

theorem retentionCavityLaw_of_realized (hr : retentionRealizedStatement) :
    retentionCavityLawStatement := by
  intro p V _ _ i
  have hK : Measurable (fun x : RetentionSiteArgs V i => x.1.1.1) := measurable_fst.fst.fst
  have ha : Measurable (fun x : RetentionSiteArgs V i => x.1.2) := measurable_fst.snd
  have h : Measurable (fun x : RetentionSiteArgs V i => cavityProfile x.1.1.1 i) :=
    Measurable.of_eval fun j => Measurable.of_eval fun k =>
      (hK.eval (a := j.val)).eval (a := k.val)
  unfold deleteSite
  have hm := (hr p (Outside i)).comp (h.prodMk ha)
  dsimp only [Function.comp_def] at hm
  exact hm

theorem retentionSiteMeasurable_of_cavity (hi : retentionLawIntegralStatement)
    (hc : retentionCavityLawStatement) (ht : retentionIncidentTestStatement) :
    retentionSiteMeasurableStatement := by
  intro p V _ _ i
  have h := (hi _ _ _ _ (hc p V i) (ht p V i)).log
  have hg := h.stronglyMeasurable.integral_prod_right' (ν := (iid (Outside i)).toMeasure)
  exact (hg.integral_prod_right' (ν := (iid (Features (Outside i))).toMeasure)).measurable

theorem retentionIncrementMeasurable_of_site (hs : retentionSiteMeasurableStatement)
    (hf : retentionFirstStatement) : retentionIncrementMeasurableStatement := by
  intro p V _ _
  have h : Measurable (fun x : Profile V × ℝ => barI p x.1 x.2) :=
    (Finset.measurable_fun_sum _ fun i _ => hs p V i).div measurable_const
  have hr : Measurable (fun K : Profile V => mean (row K)) := by
    unfold mean row
    refine Measurable.div (Finset.measurable_fun_sum _ fun i _ => ?_) measurable_const
    exact Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply i).eval (a := j)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 p.γ.toNNReal)).measurable.sub
    (measurable_const.mul (hr.sub (hf p V)))

theorem retentionMeansMeasurable_of_increment (hi : retentionIncrementMeasurableStatement)
    (hs : retentionSubsetSumStatement) : retentionMeansMeasurableStatement := by
  intro p X
  have h (s : Finset X.V) : Measurable (fun α => increment p (retained X.K α s)) := by
    refine (hi p s).comp (f := fun α => retained X.K α s) ?_
    exact Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      measurable_const.div measurable_id
  exact ⟨hs X.V (fun s α => max (optimum p - increment p (retained X.K α s)) 0)
    (fun s => (measurable_const.sub (h s)).max measurable_const),
    hs X.V (fun s α => max (increment p (retained X.K α s) - optimum p) 0)
      (fun s => ((h s).sub measurable_const).max measurable_const),
    hs X.V (fun s α => |increment p (retained X.K α s) - optimum p|)
      (fun s => ((h s).sub measurable_const).abs)⟩

end Parisi
