module
public import Parisi.AtomicApproximation.Statements.Grids

public section
open MeasureTheory Set
namespace Parisi.AtomicApproximation
open Cascade

theorem gridExistence_of_carriers (keep : PositiveCarrierStatement)
    (sort : OrderedCarrierStatement) : GridExistenceStatement := by
  intro ν hν
  obtain ⟨s, hs, hp, ha⟩ := keep ν hν
  obtain ⟨r, q, _, hq, hr⟩ := sort s hs
  refine ⟨r, q, hq, fun i => hp (q i) ?_, ?_⟩
  · exact show q i ∈ (s : Set UnitQ) from hr ▸ mem_range_self i
  · rw [hr]
    exact ha

theorem fullCdf_of_gap_top (gap : CdfGapStatement) (top : TopMassStatement) :
    FullCdfStatement := by
  intro ν r q hq
  have pos (i : Fin (r+1)) : 0 < ν.toMeasure.real {q i} :=
    ENNReal.toReal_pos (hq.2.1 i).ne' (measure_ne_top _ _)
  refine ⟨?_, ?_, top ν r q hq.1.monotone hq.2.2⟩
  · intro i j hij
    exact (lt_add_of_pos_right _ (pos j)).trans_le (gap ν (q i) (q j) (hq.1 hij))
  · intro i
    exact (pos i).trans_le (measureReal_mono (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)))

theorem gridLevels_of_cdf (cdf : FullCdfStatement) : GridLevelsStatement := by
  intro ν r q hq
  obtain ⟨hs, hp, ht⟩ := cdf ν r q hq
  refine ⟨fun _ _ h => hs (Fin.castSucc_lt_castSucc_iff.mpr h), fun i => ⟨hp i.castSucc, ?_⟩⟩
  exact (hs (Fin.castSucc_lt_last i)).trans_eq ht

end Parisi.AtomicApproximation
