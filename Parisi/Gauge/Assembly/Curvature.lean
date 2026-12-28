module
public import Parisi.Gauge.Statements.Curvature

public section
open scoped ContDiff
namespace Parisi
open Local

theorem GaugeLogCurvature_of_monomial (enc : GaugeEncodingStatement)
    (entries : GaugeEntriesStatement) (quadratic : GaugeQuadraticStatement)
    (line : GaugeLineRuleStatement) (mono : GaugeMonomialStatement)
    (reindex : GaugeReindexStatement) : GaugeLogCurvatureStatement := by
  intro V _ _ a hf z w
  let e := (Fintype.equivFin (Features V)).symm
  let x := gaugeReflect a z ∘ e
  let u := gaugeReflect a w ∘ e
  obtain ⟨hlog, hpsd⟩ := mono V a _ e
  rw [← (line _ _ hf z w).2, reindex V a (enc V a).2 _ e z w, (line _ _ hlog x u).2]
  unfold secondDir
  rw [quadratic _ _ _ (entries _ _ hlog x) u]
  exact hpsd x u

theorem GaugeCurvature_of_log (logCurv : GaugeLogCurvatureStatement)
    (smooth : GaugeSmoothStatement) (line : GaugeLineRuleStatement)
    (background : GaugeBackgroundStatement) (poly : GaugePolynomialStatement) :
    GaugeCurvatureStatement := by
  intro V _ _ a reg t
  obtain ⟨hl, hs⟩ := smooth V a reg
  refine ⟨hs t, fun z w => ?_⟩
  obtain ⟨b, c, eq⟩ := background V a t z w
  have hline : gaugeLine (gaugePotential a t) z w =
      fun r => c + b * r + sqNorm w * r ^ 2 / 2 + gaugeCopies t * gaugeLine (gaugeLogPartition a) z w r := by
    funext r
    rw [← eq r]
    rfl
  have hu : ContDiff ℝ 2 (gaugePotential a t) := (hs t).of_le (by simp)
  obtain ⟨hf, he⟩ := line _ _ hl z w
  rw [one_mul, ← (line _ _ hu z w).2, hline, poly _ hf, he]
  have hk : 0 ≤ gaugeCopies t := by cases t <;> simp [gaugeCopies]
  exact le_add_of_nonneg_right (mul_nonneg hk (logCurv V a hl z w))

theorem GaugeStrong_of_density (density : GaugeDensityStatement)
    (curv : GaugeCurvatureStatement) : GaugeStrongStatement := by
  intro V _ _ a reg t P hm hn
  exact ⟨gaugePotential a t, (curv V a reg t).1, (curv V a reg t).2, density V a reg t P hm hn⟩

end Parisi
