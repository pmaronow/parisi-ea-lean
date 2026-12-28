module
public import Parisi.Typical.Statements.Tests
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Typical

theorem typicalBlockLift_of_restore (restore : TypicalRestoreStatement) :
    TypicalBlockLiftStatement := by
  intro n F
  obtain ⟨A, hA⟩ := restore n
  refine ⟨F.comp A, fun P hP => ?_⟩
  have he : ∀ᵐ R ∂P.toMeasure, (F.comp A) (upper n R) = F (block n R) :=
    (hP.1.1.and hP.2).mono fun R hR => congrArg F (hA R hR.1 hR.2)
  exact ⟨he, integral_congr_ae he⟩

theorem typicalDetermination_of_fill (hf : TypicalFillStatement)
    (trunc : TypicalTruncLimitStatement) : TypicalDeterminationStatement := by
  intro P Q h
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := P.toMeasure) (ν := Q.toMeasure)
  intro f
  let F : C(Arr, ℝ) := ⟨f, f.continuous⟩
  refine tendsto_nhds_unique ((trunc hf P F).congr' ?_) (trunc hf Q F)
  exact (eventually_ge_atTop 2).mono fun n hn =>
    h n hn (F.comp ⟨fill n, (hf.1 n).1⟩)

theorem typicalDense_of_allTests (tests : TypicalAllTestsStatement) (lift : TypicalBlockLiftStatement)
    (up : TypicalUpperMapStatement) (cast : TypicalRealCastStatement)
    (expand : TypicalCovExpandStatement) (uncenter : TypicalUncenterStatement) :
    TypicalDenseStatement := by
  intro p P Q hP hQ ht
  constructor
  · intro n hn F
    obtain ⟨g, hg⟩ := lift n F
    exact (hg P hP).2.symm.trans ((tests p P Q ht n hn g).1.trans (hg Q hQ).2)
  · intro n hn F f
    obtain ⟨g, hg⟩ := lift n F
    obtain ⟨he, hm⟩ := hg Q hQ
    obtain ⟨hc, hc'⟩ := cast n f
    have hz := (tests p P Q ht n hn g).2 (asComplex f)
    unfold centered at hz
    rw [funext hc'] at hz
    have hu := uncenter expand Q (fun R => g (upper n R)) (realContrast n f)
      (g.continuous.comp (up n)) hc hz
    rw [← hm]
    exact (integral_congr_ae (he.mono fun R h => congrArg (· * realContrast n f R) h.symm)).trans hu

theorem typicalContrastMean_of_pair (expand : TypicalExpandContrastStatement)
    (pair : TypicalPairEntryStatement) (count : TypicalContrastCountStatement) :
    TypicalContrastMeanStatement := by
  intro P hP n hn f
  have h := expand P n (fun _ => 1) f continuous_const
  simp only [one_mul] at h
  exact h.trans (count n hn (fun j => ∫ R, f (R 0 j) ∂P.toMeasure) (pair P hP f))

theorem typicalGG_of_contrast (expand : TypicalExpandContrastStatement)
    (mean : TypicalContrastMeanStatement) (fillMaps : TypicalFillStatement) :
    TypicalGGStatement := by
  intro P hP ht n hn F f
  have h := ht n hn F f
  rw [expand P n (fun R => F (block n R)) f (F.continuous.comp (fillMaps.1 n).2),
      mean P hP n hn f] at h
  exact sub_eq_iff_eq_add.mp h

theorem typicalIdentify_of_dense (dense : TypicalDenseStatement)
    (det : TypicalDeterminationStatement) (gg : TypicalGGStatement) :
    TypicalIdentifyStatement := by
  intro p P Q hP hQ ht
  obtain ⟨he, ht'⟩ := dense p P Q hP hQ ht
  exact ⟨det P Q he, gg Q hQ.1 ht'⟩

end Parisi
