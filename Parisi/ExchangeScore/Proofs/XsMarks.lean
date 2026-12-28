module
public import Parisi.ExchangeScore.Statements.Endpoint

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.Cascade

section helpers

variable {X : Type} [MeasurableSpace X]

private theorem infinitePi_map_const {I : Type} (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → X) (hg : Measurable g) (hμ : μ.map g = μ) :
    (Measure.infinitePi fun _ : I => μ).map (fun w (b : I) => g (w b)) =
      Measure.infinitePi fun _ : I => μ := by
  have h := Measure.infinitePi_map_pi (fun _ : I => μ) (f := fun _ => g) (fun _ => hg)
  simpa only [hμ] using h

private theorem infinitePi_map_levels {r : ℕ} (κ : Fin r → Type) (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → X) (hg : Measurable g) (hμ : μ.map g = μ) :
    (Measure.infinitePi fun i : Fin r => Measure.infinitePi fun _ : κ i => μ).map
        (fun z (i : Fin r) (b : κ i) => g (z i b)) =
      Measure.infinitePi fun i : Fin r => Measure.infinitePi fun _ : κ i => μ := by
  have hF : ∀ i : Fin r, Measurable (fun (w : κ i → X) (b : κ i) => g (w b)) :=
    fun i => Measurable.of_eval fun b => hg.comp (measurable_pi_apply b)
  have h := Measure.infinitePi_map_pi (fun i : Fin r => Measure.infinitePi fun _ : κ i => μ)
    (f := fun i (w : κ i → X) (b : κ i) => g (w b)) hF
  refine h.trans ?_
  congr 1
  funext i
  exact infinitePi_map_const μ g hg hμ

end helpers

private theorem markLaw_toMeasure_eq (d : Dim) (L : Side) :
    (markLaw (r := depth d) (fun _ => iid (Torus d L))).toMeasure =
      Measure.infinitePi fun i : Fin (depth d) =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (iid (Torus d L)).toMeasure :=
  rfl

public theorem XsMarks : Parisi.XsMarksStatement := by
  intro d L π hπ
  dsimp only
  refine ⟨?_, ?_⟩
  · exact Measurable.of_eval fun k => Measurable.of_eval fun b =>
      hπ.measurable.comp ((measurable_pi_apply b).comp (measurable_pi_apply k))
  · rw [markLaw_toMeasure_eq d L]
    exact infinitePi_map_levels (fun i : Fin (depth d) => Branches (i.val + 1))
      (iid (Torus d L)).toMeasure (fun z : Vec d L => z ∘ π) hπ.measurable hπ.map_eq

end Parisi.ExchangeScore.Proofs
