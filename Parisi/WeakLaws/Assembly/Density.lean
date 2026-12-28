module
public import Parisi.WeakLaws.Statements.Density

@[expose] public section
open MeasureTheory
namespace Parisi

theorem wlDenseTests_of_dist_transfer (hd : wlIntegralDistStatement)
    (ht : wlTransferStatement) : wlDenseTestsStatement := by
  intro X _ _ _ _ _ P Q S hS h f
  apply ht
  intro ε hε
  obtain ⟨g, hg, hgf⟩ := hS f ε hε
  exact ⟨fun d => ∫ x, g x ∂(P d).toMeasure, ∫ x, g x ∂Q.toMeasure, h g hg,
    fun d => (hd X (P d) g f).trans hgf.le, (hd X Q g f).trans hgf.le⟩

theorem wlDensity_of_approx_span_dense (ha : wlApproxStatement) (hs : wlSpanStatement)
    (ht : wlDenseTestsStatement) : wlDensityStatement := by
  intro X _ _ _ _ _ P Q S hS
  refine ⟨fun h f _ => h f, fun h => ?_⟩
  exact ht X P Q (Submodule.span ℝ S : Set C(X, ℝ)) (ha X S hS) (hs X P Q S h)

theorem wlDensity_of_parts (ha : wlApproxStatement) (hs : wlSpanStatement)
    (hd : wlIntegralDistStatement) (ht : wlTransferStatement) : wlDensityStatement :=
  wlDensity_of_approx_span_dense ha hs (wlDenseTests_of_dist_transfer hd ht)

end Parisi
