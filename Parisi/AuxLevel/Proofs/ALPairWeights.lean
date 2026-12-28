module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

theorem measurable_singleton_real (s : ALSpin d L) :
    Measurable fun μ : Law (ALSpin d L) => μ.toMeasure.real {s} := by
  have h1 : Measurable fun μ : Law (ALSpin d L) => μ.toMeasure {s} :=
    (Measure.measurable_coe (measurableSet_singleton s)).comp measurable_subtype_coe
  exact h1.ennreal_toReal

theorem measurable_pairWeight {G : Env d L → Law (ALSpin d L)} (hG : Measurable G)
    (q : ALSpin d L × ALSpin d L) :
    Measurable fun ω => alPairWeight (G ω) q := by
  unfold alPairWeight
  exact ((measurable_singleton_real q.1).comp hG).mul
    ((measurable_singleton_real q.2).comp hG)

theorem isFiniteMeasure_ambient : IsFiniteMeasure (ambient d L) := by
  unfold ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

theorem pairWeight_nonneg (μ : Law (ALSpin d L)) (q : ALSpin d L × ALSpin d L) :
    0 ≤ alPairWeight μ q := by
  unfold alPairWeight
  exact mul_nonneg measureReal_nonneg measureReal_nonneg

theorem pairWeight_le_one (μ : Law (ALSpin d L)) (q : ALSpin d L × ALSpin d L) :
    alPairWeight μ q ≤ 1 := by
  unfold alPairWeight
  have h1 : μ.toMeasure.real {q.1} ≤ 1 := measureReal_le_one
  have h2 : μ.toMeasure.real {q.2} ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ μ.toMeasure.real {q.2} := measureReal_nonneg
  nlinarith [measureReal_nonneg (μ := μ.toMeasure) (s := {q.1})]

public theorem ALPairWeights : Parisi.ALPairWeightsStatement := by
  unfold ALPairWeightsStatement
  intro d L G hG
  unfold alWeights
  intro q
  have hfin : IsFiniteMeasure (ambient d L) := isFiniteMeasure_ambient
  have hm : Measurable fun ω => alPairWeight (G ω) q := measurable_pairWeight hG q
  have hnn : ∀ ω, 0 ≤ alPairWeight (G ω) q := fun ω => pairWeight_nonneg (G ω) q
  refine ⟨?_, integral_nonneg fun ω => hnn ω⟩
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (hnn ω)]
  exact pairWeight_le_one (G ω) q

end Parisi.AuxLevel.Proofs
