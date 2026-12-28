module
public import Parisi.GuerraFinite.Statements.Bonds
import Mathlib.Tactic.Positivity

public section
open MeasureTheory
namespace Parisi
open Cascade Local

theorem gfUnpack_of_pack : GFUnpackStatement := by
  intro pack I J _ _ f hf
  obtain ⟨hm, he⟩ := pack I J _ _ (iid I).toMeasure (iid J).toMeasure
    id id measurable_id Measure.map_id measurable_id Measure.map_id
  rw [← he]
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr,
    integral_map hm.aemeasurable hf.aestronglyMeasurable⟩

theorem gfShift_of_independent (pack : GFPackStatement) (unpack : GFUnpackStatement)
    (prod : GFProdSumStatement) (ls : GFLogSumIntStatement) (old : GFOldIntStatement)
    (common : GFCommonStatement) (shift : GFShiftPointStatement) : GFShiftStatement := by
  intro V _ _ _ p h
  have hm : Measurable (gfSk p h) := by
    unfold gfSk partition lin
    fun_prop
  obtain ⟨hi, he⟩ := unpack pack (Edge V) Unit _ hm
  obtain ⟨hu, hz⟩ := common p
  obtain ⟨hh, hv⟩ := prod _ _ _ _ _ _ (old ls V p h) hu
  simp only [shift V p h] at hi he
  refine ⟨hi hh, ?_⟩
  rw [he, hv, hz, add_zero]
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  exact (mul_div_cancel₀ _ hN).symm

end Parisi
