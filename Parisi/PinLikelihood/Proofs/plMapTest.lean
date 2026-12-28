module
public import Parisi.PinLikelihood.Statements.Change

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private lemma plIndicatorOne_abs_le {Ω : Type} (S : Set Ω) (z : Ω) :
    |S.indicator (fun _ : Ω => (1 : ℝ)) z| ≤ 1 := by
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    norm_num
  · rw [Set.indicator_of_notMem hz]
    norm_num

private lemma plIndicatorOne_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set Ω} (hS : MeasurableSet S) :
    (∫ z, S.indicator (fun _ : Ω => (1 : ℝ)) z ∂μ) = μ.real S :=
  integral_indicator_one (μ := μ) hS

public theorem plMapTest : Parisi.plMapTestStatement := by
  intro hmass Ω _ μ _ u A hA hu hint hH
  refine ⟨hA, ?_⟩
  refine Measure.ext fun S hS => ?_
  have hind : Measurable (S.indicator (fun _ : Ω => (1 : ℝ))) :=
    measurable_const.indicator hS
  have key := hH _ hind (plIndicatorOne_abs_le S)
  rw [hmass Ω μ u A hA hu hint S hS, key, plIndicatorOne_integral μ hS]
  exact ofReal_measureReal

end Parisi.PinLikelihood.Proofs
