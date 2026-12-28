module
public import Parisi.RetentionIdentity.Statements.Statistics

@[expose] public section
namespace Parisi
open Local

theorem riAverageStep_of_bias : riAverageStepStatement := by
  intro bias V _ _ _ a ha f g b hfg hb
  have eq : f = fun s i => g s i.val := funext fun s => funext (hfg s)
  rw [eq, bias V a ha g, funext hb]

theorem riRowMean_of_linear (bias : riBiasStatement) (enc : riEncodingStatement)
    (lin : riLinearMeanStatement) : riRowMeanStatement := by
  intro V _ _ _ K hK a ha
  exact riAverageStep_of_bias bias V a ha (fun s => row (retained K a s))
    (fun s i => riLinear a s (K i)) (row K) (fun s i => (enc V K a s i).1)
    (fun i => lin V a ha i (K i) (hK.2.2 i))

theorem riThinMean_of_linear (bias : riBiasStatement) (enc : riEncodingStatement)
    (lin : riLinearMeanStatement) : riThinMeanStatement := by
  intro V _ _ _ K hK a ha
  have h : ∀ i, (∑ s, riMark a i s * riLinear a s (fun j => K i j ^ 2 / a)) =
      rowSq K i / a := by
    intro i
    rw [lin V a ha i _ (by simp [hK.2.2 i]), ← Finset.sum_div]
    rfl
  refine (riAverageStep_of_bias bias V a ha (fun s => rowSq (retained K a s))
    (fun s i => riLinear a s (fun j => K i j ^ 2 / a)) (fun i => rowSq K i / a)
    (fun s i => (enc V K a s i).2) h).trans ?_
  unfold thin mean
  rw [← Finset.sum_div, div_right_comm]

theorem riDefectMean_of_centered (bias : riBiasStatement) (enc : riEncodingStatement)
    (center : riCenteredStatement) : riDefectMeanStatement := by
  intro V _ _ _ K hK a ha
  refine (riAverageStep_of_bias bias V a ha
    (fun s i => (row (retained K a s) i - 1)^2)
    (fun s i => (riLinear a s (K i) - 1)^2)
    (fun i => (row K i - 1)^2 + (1 - a) / a * rowSq K i)
    (fun s i => by rw [(enc V K a s i).1])
    (fun i => center V a ha i (K i) (hK.2.2 i))).trans ?_
  unfold defect thin mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]

theorem riStatistics_of_leaves (sampling : riSamplingStatement) (lin : riLinearMeanStepStatement)
    (cross : riCrossStepStatement) (sq : riSquareStepStatement) (center : riCenterStepStatement)
    (enc : riEncodingStatement) : riStatisticsStatement := by
  obtain ⟨_, _, _, mass, one, two, bias, norm⟩ := sampling
  have l := lin one
  exact ⟨norm, riRowMean_of_linear bias enc l, riThinMean_of_linear bias enc l,
    riDefectMean_of_centered bias enc (center mass l (sq (cross two)))⟩

end Parisi
