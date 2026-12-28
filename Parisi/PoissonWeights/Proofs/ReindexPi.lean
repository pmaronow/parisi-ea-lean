module
public import Parisi.PoissonWeights.Statements.Forest

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory

public theorem ReindexPi : Parisi.PoissonWeights.ReindexPiStatement := by
  intro I J X _ μ f hf

  let e : J ≃ I := Equiv.ofBijective f hf

  let p : (J → X) ≃ᵐ (I → X) := MeasurableEquiv.piCongrLeft (fun _ : I => X) e

  have hmap : (Measure.infinitePi fun j : J => (μ (f j)).toMeasure).map p =
      Measure.infinitePi fun i : I => (μ i).toMeasure :=
    Measure.infinitePi_map_piCongrLeft (X := fun _ : I => X)
      (μ := fun i : I => (μ i).toMeasure) e
  have hp : MeasurePreserving p
      (Measure.infinitePi fun j : J => (μ (f j)).toMeasure)
      (Measure.infinitePi fun i : I => (μ i).toMeasure) :=
    ⟨p.measurable, hmap⟩

  have hsymm := MeasurePreserving.symm p hp

  have hfun : (⇑p.symm : (I → X) → (J → X)) = fun g : I → X => fun j => g (f j) := by
    funext g j
    have h1 : p (p.symm g) = g := p.apply_symm_apply g
    have h2 := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : I => X) (p.symm g) j
    have h3 : (p (p.symm g)) (e j) = p.symm g j := h2
    rw [h1] at h3
    exact h3.symm
  rw [← hfun]
  exact hsymm

end Parisi.PoissonWeights.Proofs
