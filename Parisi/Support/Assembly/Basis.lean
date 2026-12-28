module
public import Parisi.Support.Statements.Basis

public section
open MeasureTheory
namespace Parisi

theorem supportIntervalMass_of_test (ht : SupportIntervalTestStatement)
    (hb : SupportEvalBoundsStatement) : SupportIntervalMassStatement := by
  intro b
  obtain ⟨f, hf, hs⟩ := ht b
  refine ⟨f, hf, fun G => ?_⟩
  rw [← hs]
  exact integral_pos_iff_support_of_nonneg (fun x => (hf x).1) (hb f hf G).1

theorem supportFromIntervals_of_neighborhood (hn : SupportNeighborhoodStatement) :
    SupportFromIntervalsStatement := by
  intro G H h
  ext x
  rw [(hn x).mem_measureSupport, (hn x).mem_measureSupport]
  exact ⟨fun hg b hx => (h b).mp (hg b hx), fun hh b hx => (h b).mpr (hh b hx)⟩

theorem supportBasis_of_intervals (hm : SupportIntervalMassStatement)
    (he : SupportFromIntervalsStatement) : SupportBasisStatement := by
  intro ν Q ht
  have hall : ∀ᵐ G ∂Q.toMeasure, ∀ b,
      0 < G.toMeasure (supportInterval b) ↔ 0 < (onSigned ν).toMeasure (supportInterval b) := by
    refine ae_all_iff.mpr fun b => ?_
    obtain ⟨f, hf, hv⟩ := hm b
    exact (ht f hf).mono fun G hG => (hv G).symm.trans (hG.trans (hv (onSigned ν)))
  exact hall.mono fun G hG => he G (onSigned ν) hG

end Parisi
