module
public import Parisi.PinSeries.Statements.Expansion

namespace Parisi.PinSeries.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped Classical

private lemma pinEvent_measurableSet (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) :
    MeasurableSet (Parisi.pinEvent B) :=
  (Set.toFinite _).measurableSet

private lemma real_cond_mul_singleton {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] (G : ProbabilityMeasure X) (P : Set X)
    (hP : MeasurableSet P) (u : X) :
    G.toMeasure.real P * (ProbabilityTheory.cond G.toMeasure P).real {u} =
      G.toMeasure.real (P ∩ {u}) := by
  have h := ProbabilityTheory.cond_mul_eq_inter hP {u} G.toMeasure
  simp only [measureReal_def]
  rw [← h, ENNReal.toReal_mul, mul_comm]

public theorem PsESingleton : Parisi.PsESingletonStatement := by
  intro d L G B hpos u
  have hne : G.toMeasure (Parisi.pinEvent B) ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hpin : (Parisi.pinned G B).toMeasure =
      ProbabilityTheory.cond G.toMeasure (Parisi.pinEvent B) := by
    simp only [Parisi.pinned, hne, ↓reduceDIte]
    rfl
  rw [hpin]
  by_cases hu : u ∈ Parisi.pinEvent B
  · simp only [hu, ↓reduceIte]
    have hset : Parisi.pinEvent B ∩ {u} = {u} :=
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hu)
    have key := real_cond_mul_singleton G (Parisi.pinEvent B)
      (pinEvent_measurableSet d L B) u
    rw [hset] at key
    exact key.symm
  · simp only [hu, ↓reduceIte]
    have hset : Parisi.pinEvent B ∩ {u} = ∅ :=
      Set.inter_singleton_eq_empty.2 hu
    have key := real_cond_mul_singleton G (Parisi.pinEvent B)
      (pinEvent_measurableSet d L B) u
    rw [hset, measureReal_empty] at key
    exact key.symm

end Parisi.PinSeries.Proofs
