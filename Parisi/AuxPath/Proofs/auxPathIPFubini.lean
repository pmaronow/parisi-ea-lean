module
public import Parisi.AuxPath.Statements.IPLog

open MeasureTheory OAI.IsingPerceptron
open Parisi.Spatial
open Parisi.AuxPath.IP

namespace Parisi.AuxPath.Proofs

private lemma twist_one_zero {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.twist (fun _ : Parisi.Torus d L => (1 : ℝ)) 0 σ = 0 := by
  simp [Parisi.Spatial.twist]

private lemma spin_integral_base (hU : Parisi.auxPathIPUniformStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (H : Energy d L) (s : ℝ)
    (z : Parisi.Spatial.Path d L) :
    ∫ σ, Real.exp (fixed (fieldEnergy H s z) 0 σ) ∂(spinRef d L).toMeasure
      = base H s z := by
  have h2 : (fun σ => fieldEnergy H s z σ
      + Parisi.Spatial.twist (fun _ : Parisi.Torus d L => (1 : ℝ)) 0 σ)
      = fieldEnergy H s z := by
    funext σ
    rw [twist_one_zero, add_zero]
  rw [hU d L (fieldEnergy H s z) 0, h2]
  rfl

private lemma product_identity (hU : Parisi.auxPathIPUniformStatement)
    (hE : Parisi.auxPathIPEnergyStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (H : Energy d L) (s : ℝ)
    (p : Coord d L) :
    ∫ w, Real.exp (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) w)
      ∂labeledSpinReference (depth d) (spinRef d L).toMeasure p.1
      = ∫ v, base H s (coordZ p v) ∂coordK p := by
  unfold labeledSpinReference coordK

  have hsec : ∀ v : LabeledLeaf (depth d),
      ∫ σ, Real.exp (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) (σ, v))
        ∂(spinRef d L).toMeasure = base H s (coordZ p v) := by
    intro v
    have hpt : (fun σ => Real.exp
          (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) (σ, v)))
        = fun σ => Real.exp (fixed (fieldEnergy H s (coordZ p v)) 0 σ) := by
      funext σ
      rw [hE d L H s p σ v]
    rw [hpt]
    exact spin_integral_base hU d L H s (coordZ p v)

  have hmeas : Measurable (fun w : Parisi.Spin (Parisi.Torus d L) × LabeledLeaf (depth d) =>
      Real.exp (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) w)) :=
    measurable_of_countable _

  have hnorm : ∀ v : LabeledLeaf (depth d),
      ∫ σ, ‖Real.exp (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) (σ, v))‖
        ∂(spinRef d L).toMeasure = base H s (coordZ p v) := by
    intro v
    exact (integral_congr_ae (ae_of_all _ (fun σ => Real.norm_of_nonneg (Real.exp_pos _).le))).trans
      (hsec v)

  have hiff : Integrable
      (fun w : Parisi.Spin (Parisi.Torus d L) × LabeledLeaf (depth d) =>
        Real.exp (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) w))
      ((spinRef d L).toMeasure.prod (labeledLeafLaw (depth d) p.1))
      ↔ Integrable (fun v => base H s (coordZ p v)) (labeledLeafLaw (depth d) p.1) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · intro h
      exact h.2.congr (ae_of_all _ (fun v => hnorm v))
    · intro h
      exact ⟨ae_of_all _ (fun v => Integrable.of_finite), h.congr (ae_of_all _ (fun v => (hnorm v).symm))⟩
  by_cases hg : Integrable (fun v => base H s (coordZ p v)) (labeledLeafLaw (depth d) p.1)
  · rw [integral_prod_symm _ (hiff.mpr hg)]
    exact integral_congr_ae (ae_of_all _ (fun v => hsec v))
  · have hF : ¬ Integrable
        (fun w : Parisi.Spin (Parisi.Torus d L) × LabeledLeaf (depth d) =>
          Real.exp (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) w))
        ((spinRef d L).toMeasure.prod (labeledLeafLaw (depth d) p.1)) :=
      fun h => hg (hiff.mp h)
    rw [integral_undef hF, integral_undef hg]

private lemma coordLog_eq_logMass (hU : Parisi.auxPathIPUniformStatement)
    (hE : Parisi.auxPathIPEnergyStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (H : Energy d L) (s : ℝ) (p : Coord d L) :
    coordLog H s p = logMass coordK coordZ (base H s) p := by
  unfold coordLog logMass
  rw [product_identity hU hE d L H s p]

public theorem auxPathIPFubini : Parisi.auxPathIPFubiniStatement := by
  unfold Parisi.auxPathIPFubiniStatement
  intro hU hE d L H s _hreg
  exact ae_of_all _ (fun p => coordLog_eq_logMass hU hE d L H s p)

end Parisi.AuxPath.Proofs
