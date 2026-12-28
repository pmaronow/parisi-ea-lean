module
public import Parisi.AuxLevel.Statements.Gaussian

@[expose] public section
open MeasureTheory
namespace Parisi
open Spatial

theorem alCoordinate_of_refresh (hr : ALRefreshStatement) (he : ALRefreshIntegralStatement)
    (hm : ALModerateStatement) (hs : ALSliceIBPStatement) (hb : ALResidualSmallStatement) :
    ALCoordinateStatement := by
  intro hga hst J inst dec i l f g hl hL hf hg hd
  have hi := hm hga J l _ hl hL (hb J i f g hf hg)
  refine ⟨hi, (he J i (hr J i) _ hi).trans ?_⟩
  simp only [hs hst J i l f g hL hf hg hd, integral_zero]

theorem alLogMeas_of_path : ALLogMeasStatement := by
  intro p d L hp σ
  have hc := ((hp.1 1 ⟨zero_le_one, le_rfl⟩).2 σ).1.continuous.measurable
  have he : alLog p σ = fun z => (∑ i, z i ^ 2) / 2 - potential p 1 σ z := by
    funext z
    exact (sub_sub_cancel _ _).symm
  rw [he]
  exact Measurable.sub (by fun_prop) hc

theorem alTests_of_growth (hm : ALModerateStatement) : ALTestsStatement := by
  intro hga p d L hp hreg F hF σ
  exact hm hga _ (alLog p σ) _ (alLogMeas_of_path p d L hp σ) (hreg.1 σ) (hF σ)

theorem alCompare_of_linear (hl : ALLinearStatement) : ALCompareStatement := by
  intro p d L F G H hf hg hh a b c h
  rw [← hl p d L F G H hf hg hh a b c]
  exact integral_nonneg fun z => Finset.sum_nonneg fun σ _ =>
    mul_nonneg (Real.exp_pos _).le (h z σ)

end Parisi
