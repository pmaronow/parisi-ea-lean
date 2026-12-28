module
public import Parisi.TorusProfile.Statements.Translation

namespace Parisi.TorusProfile.Proofs

open Parisi

private noncomputable def siteEnergy (p : Parameters) {d : Dim} {L : Side}
    (ω : Disorder d (Torus d L)) (σ : Spin (Torus d L)) (y : Torus d L) : ℝ :=
  ω y none * sign (σ y) +
    coupling p d * ∑ i, ω y (some i) * sign (σ y) * sign (σ (y + axis i))

private theorem energy_eq_sum_siteEnergy (p : Parameters) {d : Dim} {L : Side}
    (ω : Disorder d (Torus d L)) (σ : Spin (Torus d L)) :
    energy p ω σ = ∑ y, siteEnergy p ω σ y :=
  rfl

private theorem siteEnergy_shift (p : Parameters) {d : Dim} {L : Side} (a : Torus d L)
    (ω : Disorder d (Torus d L)) (σ : Spin (Torus d L)) (x : Torus d L) :
    siteEnergy p (tpNoiseShift a ω) (tpSpinShift a σ) x = siteEnergy p ω σ (a + x) := by
  unfold siteEnergy
  simp only [tpNoiseShift, tpSpinShift, add_assoc]

private theorem sum_addLeft_siteEnergy (p : Parameters) {d : Dim} {L : Side} (a : Torus d L)
    (ω : Disorder d (Torus d L)) (σ : Spin (Torus d L)) :
    ∑ x, siteEnergy p ω σ (a + x) = ∑ y, siteEnergy p ω σ y :=
  Equiv.sum_comp (Equiv.addLeft a) (siteEnergy p ω σ)

public theorem tpShiftEnergy : Parisi.tpShiftEnergyStatement := by
  unfold Parisi.tpShiftEnergyStatement
  intro p d L a ω σ
  rw [energy_eq_sum_siteEnergy, energy_eq_sum_siteEnergy]
  simp only [siteEnergy_shift]
  exact sum_addLeft_siteEnergy p a ω σ

end Parisi.TorusProfile.Proofs
