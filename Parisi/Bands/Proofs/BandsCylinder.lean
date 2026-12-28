module
public import Parisi.Bands.Statements.Maps

namespace Parisi.Bands.Proofs

private theorem cylinder_isOpen (k : ℕ) (i : Fin k) (O : Set (Parisi.Law Parisi.Signed))
    (hO : IsOpen O) : IsOpen {z : Fin k → Parisi.Law Parisi.Signed | z i ∈ O} :=
  IsOpen.preimage (continuous_apply i) hO

private theorem cylinder_measurableSet (k : ℕ) (i : Fin k) (O : Set (Parisi.Law Parisi.Signed))
    (hO : MeasurableSet O) : MeasurableSet {z : Fin k → Parisi.Law Parisi.Signed | z i ∈ O} :=
  (measurable_pi_apply i) hO

private theorem cylinder_map_real (k : ℕ) (i : Fin k) (O : Set (Parisi.Law Parisi.Signed))
    (hOm : MeasurableSet O) (X : Type) [MeasurableSpace X] (P : Parisi.Law X)
    (F : X → Fin k → Parisi.Law Parisi.Signed) (hF : Measurable F) :
    (P.map F).toMeasure.real {z | z i ∈ O} = P.toMeasure.real {x | F x i ∈ O} := by
  have h := MeasureTheory.map_measureReal_apply (μ := P.toMeasure) hF
    (cylinder_measurableSet k i O hOm)
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_map]
  exact h

public theorem BandsCylinder : Parisi.BandsCylinderStatement := by
  unfold Parisi.BandsCylinderStatement
  intro k i O hO hOm
  refine ⟨cylinder_isOpen k i O hO, cylinder_measurableSet k i O hOm, ?_⟩
  intro X _ P F hF
  exact ⟨hF (cylinder_measurableSet k i O hOm), cylinder_map_real k i O hOm X P F hF⟩

end Parisi.Bands.Proofs
