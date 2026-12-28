module
public import Parisi.PoissonWeights.Statements.Moments
public import Mathlib.MeasureTheory.Function.L2Space

public section
open MeasureTheory
namespace Parisi.PoissonWeights

theorem power_of_raw (he : ExponentsStatement) (hr : RawLawStatement)
    (ht : TotalStatement) (ha : MomentAdapterStatement) : PowerStatement := by
  intro r m h
  obtain ⟨hg, hp, hn⟩ := ha r m (he r m h)
  have hf := hr r m
  simp only [ht r m]
  exact ⟨hf.quasiMeasurePreserving.ae hg,
    fun b hb hi => hf.integrable_comp_of_integrable (hp b hb hi),
    fun b hb => hf.integrable_comp_of_integrable (hn b hb)⟩

theorem log_of_raw (he : ExponentsStatement) (hr : RawLawStatement)
    (ht : TotalStatement) (hm : MassMeasurableStatement) (ha : LogAdapterStatement) :
    LogStatement := by
  intro r m h
  have hs := ha r m (he r m h) (hr r m) (ht r m)
  have hf := (hm r m).2.ennreal_toReal.log
  exact ⟨hs, ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hs).integrable
    (by norm_num)⟩

end Parisi.PoissonWeights
