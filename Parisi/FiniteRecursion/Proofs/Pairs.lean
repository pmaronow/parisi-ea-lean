module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Parisi.Cascade

private theorem map_pairs_pi {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {n : ℕ} (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : A × B → C} (hF : Measurable F) :
    ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν)).map
      (fun u : (Fin n → A) × (Fin n → B) => fun j => F (u.1 j, u.2 j)) =
    Measure.pi fun _ : Fin n => (μ.prod ν).map F := by
  have hE : (Measure.pi fun _ : Fin n => μ.prod ν).map
      (MeasurableEquiv.arrowProdEquivProdArrow A B (Fin n)) =
      (Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν) :=
    (measurePreserving_arrowProdEquivProdArrow A B (Fin n) (fun _ => μ) (fun _ => ν)).map_eq
  have hj : ∀ j : Fin n, Measurable fun u : (Fin n → A) × (Fin n → B) => F (u.1 j, u.2 j) :=
    fun j => hF.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hG : Measurable (fun u : (Fin n → A) × (Fin n → B) => fun j => F (u.1 j, u.2 j)) :=
    Measurable.of_eval hj
  rw [← hE, Measure.map_map hG (MeasurableEquiv.measurable _)]
  exact Measure.pi_map_pi (μ := fun _ : Fin n => μ.prod ν) (f := fun _ => F)
    (fun _ => hF.aemeasurable)

public theorem Pairs : Parisi.FiniteRecursion.PairsStatement := by
  intro hobs p r n q D
  have hF : Measurable (fun u : Branches r × ℝ => readout p q D.1 D.2.2 u.1 u.2) :=
    (hobs p r q).1.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd)))
  have hI : (iid (Fin n)).toMeasure = Measure.pi fun _ : Fin n => normal.toMeasure :=
    Measure.infinitePi_eq_pi _
  calc ((draws n D.2.1).prod (iid (Fin n)).toMeasure).map
        (fun u => observation p q D.1 D.2.2 u.1 u.2)
      = ((Measure.pi fun _ : Fin n => D.2.1.toMeasure).prod
          (Measure.pi fun _ : Fin n => normal.toMeasure)).map
          (fun u : (Fin n → Branches r) × (Fin n → ℝ) =>
            fun j => readout p q D.1 D.2.2 (u.1 j) (u.2 j)) := by
        rw [hI]
        rfl
    _ = Measure.pi fun _ : Fin n =>
          ((D.2.1.toMeasure.prod normal.toMeasure).map
            (fun u : Branches r × ℝ => readout p q D.1 D.2.2 u.1 u.2)) :=
        map_pairs_pi D.2.1.toMeasure normal.toMeasure hF
    _ = draws n (oneDraw p q D) := rfl

end Parisi.FiniteRecursion.Proofs
