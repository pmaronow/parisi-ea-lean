module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma atom_measurable_aux {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) : Measurable (fun G : Parisi.Law X => Parisi.PC.Mom.atom x G) := by
  have h1 : Measurable (fun G : Parisi.Law X => G.toMeasure {x}) :=
    (Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe
  have h2 : (fun G : Parisi.Law X => Parisi.PC.Mom.atom x G) =
      fun G => (G.toMeasure {x}).toReal := rfl
  rw [h2]
  exact h1.ennreal_toReal

private lemma atom_nonneg_aux {X : Type} [MeasurableSpace X] (x : X) (G : Parisi.Law X) :
    0 ≤ Parisi.PC.Mom.atom x G :=
  measureReal_nonneg

private lemma atom_le_one_aux {X : Type} [MeasurableSpace X] (x : X) (G : Parisi.Law X) :
    Parisi.PC.Mom.atom x G ≤ 1 := by
  have : IsProbabilityMeasure G.toMeasure := G.prop
  exact measureReal_le_one

private lemma atom_sum_aux {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (G : Parisi.Law X) : ∑ x, Parisi.PC.Mom.atom x G = 1 := by
  have : IsProbabilityMeasure G.toMeasure := G.prop
  unfold Parisi.PC.Mom.atom
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

public theorem PCMomAtom : Parisi.PCMomAtomStatement := by
  intro X _ _ _
  refine ⟨fun x => ⟨atom_measurable_aux x, fun G => ⟨atom_nonneg_aux x G, atom_le_one_aux x G⟩⟩,
    fun G => atom_sum_aux G⟩

end Parisi.PinCoefficients.Proofs
