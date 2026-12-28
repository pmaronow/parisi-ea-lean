module
public import Parisi.Typical.Statements.Empirical

public section
open MeasureTheory Filter Topology TopologicalSpace
namespace Parisi
open Local Contracts Typical

theorem typicalZero_of_integral : TypicalZeroStatement := by
  intro X _ _ _ _ _ μ d hd hpos hzero
  have hi : Integrable d μ.toMeasure :=
    hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace d)
  have hae : ∀ᵐ x ∂μ.toMeasure, d x = 0 :=
    (integral_eq_zero_iff_of_nonneg hpos hi).mp hzero
  exact fun _ hx => Measure.support_subset_of_isClosed (μ := μ.toMeasure)
    (isClosed_eq hd continuous_const) hae hx

theorem typicalExtract_of_subseq (top : TypicalTopologyStatement)
    (finite : TypicalFiniteLawStatement) (weak : TypicalWeakSubseqStatement) :
    TypicalExtractStatement := by
  intro hw p C D
  obtain ⟨hb, hc, hm, _⟩ := top hw C
  choose P hP using fun n => finite (Cloud C) (D n).V (vertex p C (D n))
  obtain ⟨k, Θ, hk, hΘ⟩ := weak (Cloud C) P
  refine ⟨k, Θ, hk, fun f => ?_⟩
  exact (hΘ f).congr' (Eventually.of_forall fun n => (hP (k n) f).symm)

theorem typicalSupport_of_zero (top : TypicalTopologyStatement) (zero : TypicalZeroStatement) :
    TypicalSupportStatement := by
  intro hw p C D Θ hΘ d hd hpos hmean
  obtain ⟨hb, hc, hm, _⟩ := top hw C
  exact zero (Cloud C) Θ d hd hpos (tendsto_nhds_unique (hΘ ⟨d, hd⟩) hmean)

theorem typicalClosed_of_support (top : TypicalTopologyStatement) (supp : TypicalSupportStatement)
    (transfer : TypicalClosedTransferStatement) : TypicalClosedStatement := by
  intro hw p C D Θ hΘ
  exact transfer p C D Θ (top hw C).2.2.1 (supp hw p C D Θ hΘ)

end Parisi
