module
public import Parisi.CascadeClassification.Statements.Events

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory

private theorem integrable_of_continuous_compact {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {g : α → ℝ} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport g) (Set.subset_univ _))

public theorem BalanceTest : Parisi.CascadeClassification.BalanceTestStatement := by
  intro hB P n _hn hfL hfR F f
  dsimp only
  have hg : Continuous (fun w : Block 1 n × Signed => F w.1 * f w.2) :=
    (F.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  have hblock : Continuous (block (C := 1) n) := (hB n).1
  have hcoord : ∀ j : ℕ, Continuous (fun R : Arr => R 0 j) := fun j => ((hB n).2 j).1
  have hpair : ∀ j : ℕ, Continuous (blockPair n j) := fun j => ((hB n).2 j).2

  have key : ∀ j : ℕ, ∫ w, F w.1 * f w.2 ∂(P.toMeasure.map (blockPair n j)) =
      ∫ R, F (block n R) * f (R 0 j) ∂P.toMeasure := fun j =>
    integral_map (hpair j).measurable.aemeasurable hg.aestronglyMeasurable

  have hL : ∫ w, F w.1 * f w.2 ∂(ggLeft P n) =
      (n : ℝ) * ∫ R, F (block n R) * f (R 0 n) ∂P.toMeasure := by
    rw [ggLeft, integral_smul_measure, key n, ENNReal.toReal_natCast, smul_eq_mul]

  have : IsFiniteMeasure (P.toMeasure.map (block n)) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P.toMeasure.map (fun R : Arr => R 0 1)) :=
    Measure.isFiniteMeasure_map _ _
  have : ∀ j : ℕ, IsFiniteMeasure (P.toMeasure.map (blockPair n j)) :=
    fun j => Measure.isFiniteMeasure_map _ _
  have hA : Integrable (fun w : Block 1 n × Signed => F w.1 * f w.2)
      ((P.toMeasure.map (block n)).prod (P.toMeasure.map (fun R : Arr => R 0 1))) :=
    integrable_of_continuous_compact hg
  have hS : ∀ j ∈ Finset.Ico 1 n, Integrable (fun w : Block 1 n × Signed => F w.1 * f w.2)
      (P.toMeasure.map (blockPair n j)) := fun j _ => integrable_of_continuous_compact hg
  have hR : ∫ w, F w.1 * f w.2 ∂(ggRight P n) =
      (∫ R, F (block n R) ∂P.toMeasure) * (∫ R, f (R 0 1) ∂P.toMeasure) +
        ∑ j ∈ Finset.Ico 1 n, ∫ R, F (block n R) * f (R 0 j) ∂P.toMeasure := by
    rw [ggRight, integral_add_measure hA (integrable_finsetSum_measure.2 hS),
      integral_finsetSum_measure hS, integral_prod_mul (F : Block 1 n → ℝ) (f : Signed → ℝ),
      integral_map hblock.measurable.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map (hcoord 1).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    congr 1
    exact Finset.sum_congr rfl fun j _ => key j
  exact ⟨integrable_of_continuous_compact hg, integrable_of_continuous_compact hg, hL, hR⟩

end Parisi.CascadeClassification.Proofs
