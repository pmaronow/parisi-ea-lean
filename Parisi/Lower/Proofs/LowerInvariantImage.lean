module
public import Parisi.Lower.Statements.Topology

namespace Parisi.Lower.Proofs

open MeasureTheory

private lemma relabel_measurable {X : Type} [MeasurableSpace X] (e : Equiv.Perm ℕ) :
    Measurable (fun (R : ℕ → ℕ → X) (i j : ℕ) => R (e i) (e j)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))

public theorem LowerInvariantImage : Parisi.LowerInvariantImageStatement := by
  intro C P hC hP e
  have hR : Measurable (fun (R : Parisi.Arr) (i j : ℕ) => R (e i) (e j)) :=
    relabel_measurable e
  have hK : Measurable (fun (R : Parisi.Overlaps C.val) (i j : ℕ) => R (e i) (e j)) :=
    relabel_measurable e

  have h1 : P.toMeasure.map (fun (R : Parisi.Arr) (i j : ℕ) => R (e i) (e j)) = P.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg ProbabilityMeasure.toMeasure (hP e)

  have hfun : ((fun (R : Parisi.Overlaps C.val) (i j : ℕ) => R (e i) (e j)) ∘
      Parisi.Local.enclose C) =
      Parisi.Local.enclose C ∘ (fun (R : Parisi.Arr) (i j : ℕ) => R (e i) (e j)) := rfl
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hK hC, hfun, ← Measure.map_map hC hR, h1]

end Parisi.Lower.Proofs
