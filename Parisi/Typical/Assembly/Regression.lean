module
public import Parisi.Typical.Statements.Regression

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts Typical

theorem typicalCovWeak_of_expand (expand : TypicalCovExpandStatement)
    (weak : TypicalWeakComplexStatement) : TypicalCovWeakStatement := by
  intro c G H hG hH
  have h := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨G, hG⟩ : C(Overlaps c, ℝ))
  simp_rw [expand _ _ G H hG hH]
  exact (weak _ _ ((Complex.continuous_ofReal.comp hG).mul hH)).sub
    ((Complex.continuous_ofReal.comp h).mul (weak _ _ hH))

theorem typicalDefects_of_cov (cyl : TypicalCylindersStatement) (weak : TypicalCovWeakStatement) :
    TypicalDefectsStatement := by
  intro p C n g ω
  obtain ⟨hg, hh⟩ := cyl C.val p n g ω
  have h := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, hg⟩ : C(Overlaps C.val, ℝ))
  exact ⟨((h.comp continuous_fst).sub (h.comp continuous_snd)).abs,
    ((weak C.val _ _ hg hh).comp continuous_snd).norm⟩

theorem typicalAmbient_of_vanishing (lipTest : TypicalLipschitzStatement)
    (cont : TypicalDefectsStatement) : TypicalAmbientStatement := by
  intro hr p C D Θ hD hv x hx n hn g hg
  obtain ⟨K, hK⟩ := hg
  have reg := fun ω => hr p C D hD n (extendTest g) ω K hn K.property (lipTest n g K hK)
  constructor
  · exact sub_eq_zero.mp (abs_eq_zero.mp
      (hv _ (cont p C n g 0).1 (fun _ => abs_nonneg _) (reg 0).1 x hx))
  · intro ω
    exact norm_eq_zero.mp (hv _ (cont p C n g ω).2 (fun _ => norm_nonneg _) (reg ω).2 x hx)

theorem typicalPull_of_enclose (clip : TypicalClipStatement) (cyl : TypicalCylindersStatement)
    (pullMean : TypicalPullMeanStatement) (pullError : TypicalPullErrorStatement) :
    TypicalPullStatement := by
  intro p C P Q h n hn g hg
  obtain ⟨_, he, ve, _⟩ := clip C
  have hc := (cyl C.val p n g 0).1
  obtain ⟨hm, hw⟩ := h n hn g hg
  obtain ⟨hu, hq⟩ := pullMean C Q n g he ve hc
  refine ⟨(pullMean C P n g he ve hc).2.symm.trans (hm.trans hq), fun ω => ?_⟩
  exact (pullError p C Q n g ω he ve hc (cyl C.val p n g ω).2 hu hq).symm.trans (hw ω)

theorem typicalRegressionLimit_of_geometry (support : TypicalSupportStatement)
    (geom : TypicalGeometryStatement) (unit : TypicalUnitStatement)
    (ambient : TypicalAmbientStatement) (pull : TypicalPullStatement) :
    TypicalRegressionLimitStatement := by
  intro hr hp hw p C D Θ hD hΘ x hx
  obtain ⟨h₁, h₂⟩ := geom hp hw p C D Θ hD hΘ x hx
  obtain ⟨g₁, e₁⟩ := unit C x.1 h₁
  obtain ⟨g₂, e₂⟩ := unit C x.2 h₂
  refine ⟨g₁, g₂, e₁, e₂, pull p C _ _ ?_⟩
  rw [← e₁, ← e₂]
  exact ambient hr p C D Θ hD (support hw p C D Θ hΘ) x hx

end Parisi
