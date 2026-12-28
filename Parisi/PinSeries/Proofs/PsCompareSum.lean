module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private lemma integrable_wsum {α J : Type} [MeasurableSpace α] [Fintype J]
    {μ : Measure α} (a : J → ℝ) (g : J → α → ℝ) (h : ∀ j, Integrable (g j) μ) :
    Integrable (fun z => ∑ j, a j * g j z) μ :=
  integrable_finsetSum _ fun j _ => (h j).const_mul (a j)

private lemma integral_wsum {α J : Type} [MeasurableSpace α] [Fintype J]
    {μ : Measure α} (a : J → ℝ) (g : J → α → ℝ) (h : ∀ j, Integrable (g j) μ) :
    ∫ z, ∑ j, a j * g j z ∂μ = ∑ j, a j * ∫ z, g j z ∂μ :=
  (integral_finsetSum _ fun j _ => (h j).const_mul (a j)).trans
    (Finset.sum_congr rfl fun _ _ => integral_const_mul _ _)

private lemma wsum_le {J : Type} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (c : ℝ)
    (x y : J → ℝ) (h : ∀ j, x j ≤ Real.exp c * y j) :
    ∑ j, a j * x j ≤ Real.exp c * ∑ j, a j * y j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc a j * x j ≤ a j * (Real.exp c * y j) := mul_le_mul_of_nonneg_left (h j) (ha j)
    _ = Real.exp c * (a j * y j) := by ring

private lemma psCompare_iff {I : Type} [DecidableEq I] {μ : Measure (I → ℝ)}
    {f : (I → ℝ) → ℝ} {M : Finset I} {c : ℝ} :
    Parisi.psCompare μ f M c ↔
      Integrable f μ ∧
      Integrable (fun z => f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) μ ∧
      (∫ z, f z ∂μ) ≤ Real.exp c * ∫ z, f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ ∧
      (∫ z, f (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z) ∂μ) ≤ Real.exp c * ∫ z, f z ∂μ :=
  Iff.rfl

public theorem PsCompareSum : Parisi.PsCompareSumStatement := by
  intro I J _ _ _ M c f a ha hf
  rw [psCompare_iff]
  have h1 : ∀ j, Integrable (f j) (Parisi.iid I).toMeasure :=
    fun j => (psCompare_iff.mp (hf j)).1
  have h0 : ∀ j, Integrable (fun z => f j (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z))
      (Parisi.iid I).toMeasure :=
    fun j => (psCompare_iff.mp (hf j)).2.1
  have e1 := integral_wsum a f h1
  have e0 := integral_wsum a (fun j z => f j (Parisi.Local.heatPoint (Parisi.psStart M) 1 0 z)) h0
  refine ⟨integrable_wsum a f h1, integrable_wsum a _ h0, ?_, ?_⟩
  · rw [e1, e0]
    exact wsum_le a ha c _ _ fun j => (psCompare_iff.mp (hf j)).2.2.1
  · rw [e1, e0]
    exact wsum_le a ha c _ _ fun j => (psCompare_iff.mp (hf j)).2.2.2

end Parisi.PinSeries.Proofs
