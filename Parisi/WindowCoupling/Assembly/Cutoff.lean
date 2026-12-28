module
public import Parisi.WindowCoupling.Statements.Cutoff
import Mathlib.Tactic.Linarith

public section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts Main

theorem wcMixedControl_of_pairLaw (hp : WCPairLawStatement) : WCMixedControlStatement := by
  intro hr p Λ hm b hb ε hε
  apply (hm (b+1) (add_pos hb zero_lt_one) ε hε).mono
  intro d h L A x hx y z hy hz hne
  let F := fun s t : Spin (Torus d L) => sign (s y) * sign (t y) * (sign (s z) * sign (t z))
  exact ⟨(hp hr _ (finite p d L) F 0 1).1, h L y z (hx y z hy hz hne) .same⟩

theorem wcUniformCutoff_of_moment_reciprocal_mixed_labels (hm : WCMomentStatement)
    (hs : WCReciprocalStatement) (hc : WCMixedControlStatement) (hl : WCLabelsStatement) :
    WCUniformCutoffStatement := by
  intro hw hr p Λ hmix b hb δ hδ
  obtain ⟨N, hN, hsize⟩ := hs δ hδ
  have hε : 0 < δ / 8 := div_pos hδ (by norm_num)
  have hd : ∀ᶠ d : Dim in atTop, N ≤ d.val :=
    tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop N)
  refine ⟨N, hN, ?_⟩
  apply (hd.and (hc hr p Λ hmix b hb (δ/8) hε)).mono
  intro d h L A x hA hx
  have hm' := (hm Λ).2.2
  have hS := hsize _ _ hA h.1
  have hpair := h.2 L A x hx
  have hquad := (hw d L x A).2.2.2 p (pairMoment Λ .same) (δ/8) hm'.2 hε.le
    (fun y z hy hz hne => (hpair y z hy hz hne).2)
  refine ⟨(hl hr p d L A x 0 1).2.1, hquad.trans_lt ?_⟩
  linarith only [hS.2, mul_nonneg hm'.1 hS.1]

theorem wcBaseLimit_of_uniformCutoff (hc : WCUniformCutoffStatement) :
    WCBaseLimitStatement := by
  intro hw hr p Λ hm k L A x b hb hsize hrange l
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨N, _, hN⟩ := hc hw hr p Λ hm b hb δ hδ
  apply (hN.and ((hsize N).and hrange)).mono
  intro d hd
  have he := hd.1 (L d) (A d l) (x d) (hd.2.1 l) (hd.2.2 l)
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg he.1] using! he.2

theorem wcAllLabelsLimit_of_labels (hl : WCLabelsStatement) : WCAllLabelsLimitStatement := by
  intro hr p k L A x hbase l i j
  have he (d : Dim) := (hl hr p d (L d) (A d l) (x d) i j).2.2
  by_cases h : i = j
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun d => ((he d).1 h).symm)
  · exact (hbase l).congr' (Eventually.of_forall fun d => ((he d).2 h).symm)

end Parisi
