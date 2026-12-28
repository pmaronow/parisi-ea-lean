module
public import Parisi.Permutations.Statements.Gibbs

public section
namespace Parisi
open Local MeasureTheory

theorem permPairIntegral_of_tests (htest : PermPairTestStatement)
    (hm : PermPairMeasurableStatement) : PermPairIntegralStatement := by
  intro V _ P i j
  have hle (G : Law (Spin V)) := (htest V i j G).2.2.2
  have hi : Integrable (fun G => twoPoint G i j ^ 2) P.toMeasure :=
    (integrable_const (μ := P.toMeasure) (1 : ℝ)).mono' (hm V i j).aestronglyMeasurable
      (ae_of_all _ fun G => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hle G)
  refine ⟨hi, integral_congr_ae (ae_of_all _ fun G => ?_), ?_,
    integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  · exact congrArg (fun x : ℝ => x ^ 2) (htest V i j G).2.1
  · simp_rw [fun G => (htest V i j G).2.2.1, one_pow]
    simp
  · simpa using integral_mono hi (integrable_const (μ := P.toMeasure) (1 : ℝ)) hle

theorem permPairFacts_of_integral (hm : PermRealizedStatement)
    (h : PermPairIntegralStatement) : PermPairFactsStatement := by
  intro p V _ _ K
  have hP := h V (profileEnsemble p K)
  exact ⟨hm p V K, fun i j => (hP i j).2.1, fun i => (hP i i).2.2.1,
    fun i j => (hP i j).2.2.2⟩

theorem permEdgeMoment_of_spinSum (hm : PermRealizedStatement)
    (h : PermPairIntegralStatement) (hs : PermSpinSumStatement) : PermEdgeMomentStatement := by
  intro p V _ _ K e i j he
  have hmK := hm p V K
  have hi := (h V (profileEnsemble p K) i j).1
  change Integrable (fun G => twoPoint G i j ^ 2)
    ((iid (Features V)).toMeasure.map (profileKernel p K).realized) at hi
  have hpull := hi.comp_measurable hmK
  have heq := integral_map hmK.aemeasurable hi.aestronglyMeasurable
  simp only [Function.comp_def, fun z => hs p V K z e i j he] at hpull heq
  exact ⟨hpull, heq.symm⟩

end Parisi
