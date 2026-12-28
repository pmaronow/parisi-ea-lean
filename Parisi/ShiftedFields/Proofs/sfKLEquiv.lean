module
public import Parisi.ShiftedFields.Statements.Product
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory InformationTheory

private lemma klDiv_map_measurableEquiv_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv (P.map e) (Q.map e) ≤ klDiv P Q :=
  klDiv_map_le P Q e.measurable

private lemma map_symm_map_measurableEquiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (P : Measure X) : (P.map e).map e.symm = P := by
  rw [Measure.map_map e.symm.measurable e.measurable]
  simp

private lemma klDiv_map_measurableEquiv_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (P.map e) (Q.map e) = klDiv P Q := by
  apply le_antisymm (klDiv_map_measurableEquiv_le e P Q)
  have h := klDiv_map_measurableEquiv_le e.symm (P.map e) (Q.map e)
  rwa [map_symm_map_measurableEquiv e P, map_symm_map_measurableEquiv e Q] at h

public theorem sfKLEquiv : Parisi.sfKLEquivStatement := by
  intro X Y _ _ e P Q _ _
  exact klDiv_map_measurableEquiv_eq e P Q

end Parisi.ShiftedFields.Proofs
