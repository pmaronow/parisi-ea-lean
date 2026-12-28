module
public import Parisi.Stability.Statements.Limit
import Mathlib.Analysis.Convex.Integral

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

theorem stabilityIntegratedTail_of_parts
    (phiInt : stabilityPhiIntegrableStatement) (mom : stabilityMomentRegularStatement)
    (residual : stabilityTailIntegralStatement) : stabilityIntegratedTailStatement := by
  intro recu weak p Y h hh
  obtain ⟨hint, he⟩ := residual p Y h (phiInt recu weak p Y h) ((mom weak).2 Y)
  rw [← he]
  refine (convex_Icc _ _).integral_mem isClosed_Icc ?_ hint
  exact ae_of_all _ fun ν => by
    simpa only [abs_of_nonneg hh] using ((recu.2 p).2 ν h).2

theorem stabilityTail_of_parts
    (estimate : stabilityIntegratedTailStatement) (lim : stabilityTailSqueezeStatement) :
    stabilityTailStatement := by
  intro recu weak p Y
  exact lim p.t _ (fun h => mixI p Y h - h) (estimate recu weak p Y)

theorem stabilityCluster_of_parts
    (pointwise : stabilityPointwiseStatement) (complement : stabilityComplementLimitStatement) :
    stabilityClusterStatement := by
  intro sens profile lower classification weak p C D Y reg mix
  obtain ⟨uniform, hint, field, _⟩ := (lower p C D reg).2 Y mix
  exact ⟨pointwise (fun n => barI p (D n).K) (mixI p Y) uniform, hint, field,
    complement sens profile classification weak p C D Y reg mix⟩

theorem stabilityConstant_of_centered : stabilityConstantStatement := by
  intro p D E Y Z d e center h
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (((e.1 h).sub (d.1 h)).sub ((e.1 0).sub (d.1 0))) (center h))

theorem stabilityMomentEq_of_complement : stabilityMomentEqStatement := by
  intro p D E Y Z d e close
  exact sub_eq_zero.mp (tendsto_nhds_unique (e.2.2.2.sub d.2.2.2) close)

theorem stabilityTailIdentify_of_tail (tail : stabilityTailStatement) :
    stabilityTailIdentifyStatement := by
  intro recu weak p Y Z hm hc
  have hd := (tail recu weak p Z).sub (tail recu weak p Y)
  rw [hm, sub_self] at hd
  have hz : Tendsto (fun _ : ℝ => mixI p Z 0 - mixI p Y 0) atTop (𝓝 0) :=
    hd.congr (fun h => (sub_sub_sub_cancel_right _ _ h).trans (hc h))
  have hzero := tendsto_nhds_unique tendsto_const_nhds hz
  exact funext fun h => sub_eq_zero.mp ((hc h).trans hzero)

theorem stabilityIdentify_of_parts
    (constant : stabilityConstantStatement) (matchMoment : stabilityMomentEqStatement)
    (identify : stabilityTailIdentifyStatement) : stabilityIdentifyStatement := by
  intro recu weak p D E Y Z d e center close
  exact identify recu weak p Y Z (matchMoment p D E Y Z d e close)
    (constant p D E Y Z d e center)

end Parisi
