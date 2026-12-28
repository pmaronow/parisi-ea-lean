module
public import Parisi.Brascamp.Statements.Transport

namespace Parisi.Brascamp.Proofs

open MeasureTheory Set
open scoped ENNReal
open Parisi Local SpinGlass.Internal

private lemma blCoords_eq_piCongrLeft {I : Type} [Fintype I] {n : ℕ} (e : Fin n ≃ I) :
    ⇑(Parisi.blCoords e) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e) := by
  funext x
  funext i
  rfl

private lemma blCoords_measurableEmbedding {I : Type} [Fintype I] {n : ℕ} (e : Fin n ≃ I) :
    MeasurableEmbedding (Parisi.blCoords e) := by
  rw [blCoords_eq_piCongrLeft e]
  exact (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e).measurableEmbedding

private lemma blCoords_volume {I : Type} [Fintype I] {n : ℕ} (e : Fin n ≃ I) :
    MeasurePreserving (Parisi.blCoords e) volume volume := by
  rw [blCoords_eq_piCongrLeft e]
  exact volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e

private lemma blCoords_lintegral {I : Type} [Fintype I] {n : ℕ} (e : Fin n ≃ I)
    (ρ : (I → ℝ) → ℝ≥0∞) :
    (∫⁻ y, ρ (Parisi.blCoords e y)) = ∫⁻ x, ρ x :=
  (blCoords_volume e).lintegral_comp_emb (blCoords_measurableEmbedding e) ρ

private lemma blCoords_map_withDensity {I : Type} [Fintype I] {n : ℕ} (e : Fin n ≃ I)
    (ρ : (I → ℝ) → ℝ≥0∞) :
    Measure.map (Parisi.blCoords e)
        (volume.withDensity (fun y => ρ (Parisi.blCoords e y))) =
      volume.withDensity ρ := by
  have hT := blCoords_measurableEmbedding e
  ext A hA
  rw [hT.map_apply, withDensity_apply _ (hT.measurable hA), withDensity_apply _ hA,
    (blCoords_volume e).setLIntegral_comp_preimage_emb hT ρ A]

public theorem blReindex : Parisi.blReindexStatement := by
  unfold Parisi.blReindexStatement
  intro I _ n e P U Z hZ hP
  have hmass : (∫⁻ y, ENNReal.ofReal (Real.exp (-U (Parisi.blCoords e y)))) = Z :=
    (blCoords_lintegral e (fun x => ENNReal.ofReal (Real.exp (-U x)))).trans hZ
  have hbl : boltzmannLaw (U ∘ Parisi.blCoords e) =
      Z⁻¹ • volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U (Parisi.blCoords e y)))) := by
    have hmass' : (∫⁻ x, ENNReal.ofReal (Real.exp (-(U ∘ Parisi.blCoords e) x))) = Z := hmass
    show (∫⁻ x, ENNReal.ofReal (Real.exp (-(U ∘ Parisi.blCoords e) x)))⁻¹ •
        volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-(U ∘ Parisi.blCoords e) x))) =
      Z⁻¹ • volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U (Parisi.blCoords e y))))
    rw [hmass']
    rfl
  refine ⟨hmass, ?_⟩
  refine ⟨(blCoords_measurableEmbedding e).measurable, ?_⟩
  rw [hbl, Measure.map_smul _ (blCoords_measurableEmbedding e).measurable.aemeasurable,
    blCoords_map_withDensity e (fun x => ENNReal.ofReal (Real.exp (-U x))), hP]

end Parisi.Brascamp.Proofs
