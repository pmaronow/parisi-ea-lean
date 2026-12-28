module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory ProbabilityTheory Parisi Parisi.Spatial Parisi.Cascade

private abbrev psrLevelMap (d : Dim) (L : Side) (r : ℕ) :
    Marks (depth d) (Vec d L) →
      ((j : Fin (depth d)) → (↥(psPrefixes d r j) × Torus d L → ℝ)) :=
  fun z j a => z j a.1.val a.2

private abbrev psrFlatCurry (d : Dim) (L : Side) (r : ℕ) :
    ((j : Fin (depth d)) → (↥(psPrefixes d r j) × Torus d L → ℝ)) ≃ᵐ
      ((Σ j : Fin (depth d), ↥(psPrefixes d r j) × Torus d L) → ℝ) :=
  (MeasurableEquiv.piCurry
    (κ := fun j : Fin (depth d) => ↥(psPrefixes d r j) × Torus d L)
    (fun (j : Fin (depth d)) (_ : ↥(psPrefixes d r j) × Torus d L) => ℝ)).symm

private theorem psrLevelMap_measurable (hlevel : PsProjectLevelStatement)
    (d : Dim) (L : Side) (r : ℕ) : Measurable (psrLevelMap d L r) := by
  exact Measurable.of_eval fun j =>
    (hlevel d L r j).measurable.comp (measurable_pi_apply j)

private theorem psrLevelMap_map (hlevel : PsProjectLevelStatement)
    (d : Dim) (L : Side) (r : ℕ) :
    (markLaw (r := depth d) (fun _ => iid (Torus d L))).toMeasure.map (psrLevelMap d L r) =
      Measure.infinitePi fun j : Fin (depth d) =>
        (iid (↥(psPrefixes d r j) × Torus d L)).toMeasure := by
  have hf : ∀ j : Fin (depth d),
      Measurable (fun (z : Branches (j.val + 1) → Vec d L)
        (a : ↥(psPrefixes d r j) × Torus d L) => z a.1.val a.2) :=
    fun j => (hlevel d L r j).measurable
  have h := Measure.infinitePi_map_pi
    (fun j : Fin (depth d) =>
      Measure.infinitePi fun _ : Branches (j.val + 1) => (iid (Torus d L)).toMeasure)
    (f := fun (j : Fin (depth d)) (z : Branches (j.val + 1) → Vec d L)
      (a : ↥(psPrefixes d r j) × Torus d L) => z a.1.val a.2) hf
  have factors : (fun j : Fin (depth d) =>
      (Measure.infinitePi fun _ : Branches (j.val + 1) => (iid (Torus d L)).toMeasure).map
        (fun (z : Branches (j.val + 1) → Vec d L)
          (a : ↥(psPrefixes d r j) × Torus d L) => z a.1.val a.2)) =
      fun j : Fin (depth d) => (iid (↥(psPrefixes d r j) × Torus d L)).toMeasure :=
    funext fun j => (hlevel d L r j).map_eq
  rw [factors] at h
  exact h

private theorem psrFlatCurry_map (d : Dim) (L : Side) (r : ℕ) :
    (Measure.infinitePi fun j : Fin (depth d) =>
        (iid (↥(psPrefixes d r j) × Torus d L)).toMeasure).map (psrFlatCurry d L r) =
      (iid (PsIndex d L r)).toMeasure :=
  Measure.infinitePi_map_piCurry_symm (fun _ _ => gaussianReal 0 1)

public theorem PsProjectRule : Parisi.PsProjectRuleStatement := by
  intro hlevel d L r
  have hΨ : MeasurePreserving (psrLevelMap d L r)
      (markLaw (r := depth d) (fun _ => iid (Torus d L))).toMeasure
      (Measure.infinitePi fun j : Fin (depth d) =>
        (iid (↥(psPrefixes d r j) × Torus d L)).toMeasure) :=
    ⟨psrLevelMap_measurable hlevel d L r, psrLevelMap_map hlevel d L r⟩
  have hΦ : MeasurePreserving (psrFlatCurry d L r)
      (Measure.infinitePi fun j : Fin (depth d) =>
        (iid (↥(psPrefixes d r j) × Torus d L)).toMeasure)
      (iid (PsIndex d L r)).toMeasure :=
    ⟨(psrFlatCurry d L r).measurable, psrFlatCurry_map d L r⟩
  exact hΦ.comp hΨ

end Parisi.PinSeries.Proofs
