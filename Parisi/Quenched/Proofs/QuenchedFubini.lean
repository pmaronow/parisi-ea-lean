module
public import Parisi.Quenched.Statements.Replica
public import Mathlib.MeasureTheory.Integral.Pi

namespace Parisi

open MeasureTheory

private theorem quenchedFubini_coord {X : Type} [MeasurableSpace X] {n : ℕ}
    (D : Law X) (h : Fin n → X → ℝ) (hh : ∀ i, Integrable (h i) D.toMeasure) :
    Integrable (fun y : Fin n → X => ∏ i, h i (y i))
        (Measure.pi fun _ : Fin n => D.toMeasure) ∧
      (∫ y, ∏ i, h i (y i) ∂(Measure.pi fun _ : Fin n => D.toMeasure)) =
        ∏ i, ∫ x, h i x ∂D.toMeasure :=
  ⟨Integrable.fintype_prod hh,
    integral_fintype_prod_eq_prod (E := fun _ : Fin n => X)
      (μ := fun _ : Fin n => D.toMeasure) (fun i x => h i x)⟩

public theorem QuenchedFubini : QuenchedFubiniStatement := by
  intro Ω X _ _ P D n T hT h hh
  obtain ⟨hG, hGint⟩ := quenchedFubini_coord D h hh
  have hGmap : Integrable (fun y : Fin n → X => ∏ i, h i (y i)) (P.toMeasure.map T) := by
    rw [hT.map_eq]
    exact hG
  have hint : Integrable (fun ω => ∏ i, h i (T ω i)) P.toMeasure :=
    hT.integrable_comp_of_integrable hG
  refine ⟨hint, ?_⟩
  have hcomp : (∫ ω, ∏ i, h i (T ω i) ∂P.toMeasure) =
      ∫ y, ∏ i, h i (y i) ∂(P.toMeasure.map T) :=
    (integral_map hT.measurable.aemeasurable hGmap.aestronglyMeasurable).symm
  rw [hcomp, hT.map_eq]
  exact hGint

end Parisi

namespace Parisi.Quenched.Proofs

public theorem QuenchedFubini : Parisi.QuenchedFubiniStatement :=
  _root_.Parisi.QuenchedFubini

end Parisi.Quenched.Proofs
