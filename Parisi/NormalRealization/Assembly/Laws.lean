module
public import Parisi.NormalRealization.Assembly.Factor
public import Parisi.NormalRealization.Statements.Laws
public import Parisi.Local.Interface
public import Parisi.Cascade.Interface

public section
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Parisi
open Contracts

theorem nrEqualGram_of_gaussian (gaussian : GaussianStatement) : nrEqualGramStatement := by
  intro I J K _ _ _ B D h
  have laws := gaussian.2.2.2.2 J K I B D h
  refine ⟨by fun_prop, by fun_prop, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure laws

theorem nrRectangular_of_gram (psd : nrRectPSDStatement) (rows : nrSqrtRowsStatement)
    (canonical : nrCanonicalStatement) (compareRows : nrEqualGramStatement) :
    nrRectangularStatement := by
  intro I _ _
  refine ⟨(canonical I).1, ?_⟩
  intro J _ A B h
  have hA := psd I J A B h
  have law := compareRows I J I B (fun i j => CFC.sqrt A i j)
    (fun i k => (h i k).trans (rows I A hA i k).symm)
  exact ⟨hA, law.1, law.2.2.trans ((canonical I).2 A)⟩

theorem nrSampler_of_factor (factor : nrFactorStatement) (action : nrJointActionStatement)
    (rect : nrRectangularStatement) : nrSamplerStatement := by
  intro I _ _
  obtain ⟨B, hc, hm, gram⟩ := factor I
  obtain ⟨hcont, hmeas⟩ := action I B hc hm
  refine ⟨?_, B, hc, gram, hcont, hmeas, fun A hA => ((rect I).2 I A (B A) (gram A hA)).2⟩
  have h : Measurable (fun A : Matrix I I ℝ => multivariateGaussian 0 A) :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk measurable_id)
  exact (Measure.measurable_map _ (rect I).1).comp h

theorem nrNormalRealization_of_sampler (sampler : nrSamplerStatement)
    (rect : nrRectangularStatement) : NormalRealizationStatement := by
  intro I _ _
  obtain ⟨B, hc, gram, _⟩ := (sampler I).2
  refine ⟨⟨B, hc, gram⟩, ?_⟩
  intro J _ A D h
  obtain ⟨hA, law⟩ := (rect I).2 J A D h
  exact ⟨hA, law.map_eq⟩

end Parisi
