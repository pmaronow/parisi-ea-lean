module
public import Parisi.PinRemoval.Statements.Marks

namespace Parisi.PinRemoval.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure (I : Type) :
    (iid I).toMeasure = Measure.infinitePi (fun _ : I => gaussianReal 0 1) := rfl

private lemma restrict_map (A V : Type) (s : Finset A) :
    (Measure.infinitePi (fun _ : A => (iid V).toMeasure)).map s.restrict =
      Measure.infinitePi (fun _ : ↥s => (iid V).toMeasure) := by
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_eq_pi]

private lemma curry_map (I V : Type) :
    (Measure.infinitePi (fun _ : I => (iid V).toMeasure)).map
        (MeasurableEquiv.curry I V ℝ).symm =
      (iid (I × V)).toMeasure := by
  simp only [iid_toMeasure]
  exact Measure.infinitePi_map_curry_symm (fun _ _ => gaussianReal 0 1)

public theorem pinRemovalRestrict : Parisi.pinRemovalRestrictStatement := by
  intro A V s
  dsimp only
  have hmeas : Measurable (fun (z : A → V → ℝ) (j : ↥s × V) => z j.1.val j.2) := by
    fun_prop
  refine ⟨hmeas, ?_⟩
  have e : (fun (z : A → V → ℝ) (j : ↥s × V) => z j.1.val j.2) =
      (MeasurableEquiv.curry ↥s V ℝ).symm ∘ s.restrict := rfl
  have hr : Measurable (s.restrict : (A → V → ℝ) → (↥s → V → ℝ)) := by
    fun_prop
  rw [e, ← Measure.map_map (MeasurableEquiv.curry ↥s V ℝ).symm.measurable hr,
    restrict_map, curry_map]

end Parisi.PinRemoval.Proofs
