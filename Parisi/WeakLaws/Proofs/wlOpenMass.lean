module
public import Parisi.WeakLaws.Statements.Topology
public import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Parisi.WeakLaws.Proofs

open MeasureTheory TopologicalSpace Filter Set Topology

private lemma openMass_lowerSemicontinuous (X : Type) [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MetrizableSpace X] [CompactSpace X] (O : Set X) (hO : IsOpen O) :
    LowerSemicontinuous (fun G : Parisi.Law X => G.toMeasure O) :=
  lowerSemicontinuous_iff_le_liminf.mpr fun G =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (tendsto_id (α := Parisi.Law X) (x := 𝓝 G)) hO

private lemma openMass_set_eq (X : Type) [MeasurableSpace X] (O : Set X) (c : ℝ) (hc : 0 ≤ c) :
    {G : Parisi.Law X | c < G.toMeasure.real O} =
      (fun G : Parisi.Law X => G.toMeasure O) ⁻¹' Ioi (ENNReal.ofReal c) := by
  ext G
  show c < G.toMeasure.real O ↔ ENNReal.ofReal c < G.toMeasure O
  rw [measureReal_def, ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top _ _)]

private lemma openMass_isOpen (X : Type) [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MetrizableSpace X] [CompactSpace X] (O : Set X) (hO : IsOpen O) (c : ℝ) :
    IsOpen {G : Parisi.Law X | c < G.toMeasure.real O} := by
  rcases lt_or_ge c 0 with hc | hc
  · have huniv : {G : Parisi.Law X | c < G.toMeasure.real O} = univ :=
      Set.eq_univ_of_forall fun G => lt_of_lt_of_le hc measureReal_nonneg
    rw [huniv]
    exact isOpen_univ
  · rw [openMass_set_eq X O c hc]
    exact (openMass_lowerSemicontinuous X O hO).isOpen_preimage _

public theorem wlOpenMass : Parisi.wlOpenMassStatement := by
  intro X _ _ _ _ _ O hO c
  exact openMass_isOpen X O hO c

end Parisi.WeakLaws.Proofs
