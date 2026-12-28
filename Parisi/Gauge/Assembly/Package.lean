module
public import Parisi.Packages.Interface
public import Parisi.Gauge.Assembly.Sampling
public import Parisi.Gauge.Assembly.Measures
public import Parisi.Gauge.Assembly.Density
public import Parisi.Gauge.Assembly.Curvature

public section
open MeasureTheory
namespace Parisi
open Local Contracts

theorem gaugePackage_of_laws (action : GaugeActionStatement) (weights : GaugeWeightsStatement)
    (laws : GaugeMeasuresStatement) (strong : GaugeStrongStatement)
    (center : GaugeCenteringStatement) : GaugePackageStatement := by
  intro kernel _replicas gauss V _ _ a
  have reg := weights V a fun z => (kernel.1 V (amplitudeEnergy a z)).1
  obtain ⟨hm, hl⟩ := laws V a reg
  obtain ⟨hg, hw⟩ := action V a
  have test (t : Option (Spin V)) (f : Noise V → ℝ) (hf : Measurable f)
      (hb : ∀ z, |f z| ≤ 1) :
      (∫ z, gaugeDraw a t f z ∂(iid (Features V)).toMeasure) = ∫ z, f z ∂gaugeSlice a t := by
    have hi : Integrable f (iid (Features V)).toMeasure :=
      Integrable.of_bound hf.aestronglyMeasurable 1
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hb z)
    exact ((hl t).1 f hi).2.2
  refine ⟨fun σ => (hg σ).2, hw, ?_, test none, fun τ => ⟨test (some τ), ?_⟩⟩
  · obtain ⟨_, hp, P, hn, he⟩ := hl none
    refine ⟨P, ?_, strong V a reg none P hp hn⟩
    rw [hm, ENNReal.ofReal_one, one_smul] at he
    exact he.symm
  · obtain ⟨_, hp, P, hn, he⟩ := hl (some τ)
    exact ⟨P, 2 ^ Fintype.card V * gaugeMass a (some τ), mul_pos (by positivity) hp, he,
      strong V a reg (some τ) P hp hn, center gauss V a reg τ P hp hn⟩

theorem gaugePackage_of_leaves
    (chars : GaugeCharactersStatement)
    (reflections : GaugeReflectionStatement)
    (dictionary : GaugeDictionaryStatement)
    (preserve : GaugePreservingStatement)
    (equiv : GaugeEquivarianceStatement)
    (weights : GaugeWeightsStatement)
    (transport : GaugeTransportStatement)
    (mass : GaugeConstantStatement)
    (weighted : GaugeWeightedStatement)
    (sums : GaugeSumIdentitiesStatement)
    (bounds : GaugeSampleBoundsStatement)
    (marginalize : GaugeMarginalizeStatement)
    (count : GaugeCountStatement)
    (norm : GaugeNormalizeStatement)
    (integrate : GaugeIntegrateStatement)
    (coordinate : GaugeCoordinateStatement)
    (odd : GaugeOddStatement)
    (reweight : GaugeReweightStatement)
    (single : GaugeMarginalDensityStatement)
    (pair : GaugeJointDensityStatement)
    (scale : GaugeScaleDensityStatement)
    (entries : GaugeEntriesStatement)
    (quadratic : GaugeQuadraticStatement)
    (line : GaugeLineRuleStatement)
    (mono : GaugeMonomialStatement)
    (reindex : GaugeReindexStatement)
    (smooth : GaugeSmoothStatement)
    (background : GaugeBackgroundStatement)
    (poly : GaugePolynomialStatement) : GaugePackageStatement := by
  have enc := GaugeEncoding_of_characters chars dictionary
  have action := GaugeAction_of_encoding enc preserve equiv
  have sampling := GaugeSampling_of_transport enc reflections preserve transport mass weighted
    sums bounds marginalize
  have laws := GaugeMeasures_of_sampling sampling count norm integrate
  have center := GaugeCentering_of_odd enc reflections transport sampling integrate coordinate odd
  have density := GaugeDensity_of_reflection enc reflections reweight single pair scale
  have logCurv := GaugeLogCurvature_of_monomial enc entries quadratic line mono reindex
  have curv := GaugeCurvature_of_log logCurv smooth line background poly
  exact gaugePackage_of_laws action weights laws (GaugeStrong_of_density density curv) center

end Parisi
