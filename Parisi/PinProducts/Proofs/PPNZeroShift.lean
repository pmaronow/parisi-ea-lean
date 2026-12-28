module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

private theorem mem_pin_iff {d : Parisi.Dim} {L : Parisi.Side}
    {B : Finset (Parisi.Torus d L)} {σ : Parisi.Spin (Parisi.Torus d L)} :
    σ ∈ Parisi.pinEvent B ↔ ∀ x ∈ B, σ x = true :=
  Iff.rfl

private theorem column_pin {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (a : ℝ) (z : Parisi.Noise (Parisi.Torus d L))
    (σ : Parisi.Spin (Parisi.Torus d L)) (hσ : σ ∈ Parisi.pinEvent B)
    (e : Parisi.Features (Parisi.Torus d L)) :
    a * (z e - Parisi.PP.zeroPins B z e) * Parisi.feature σ e =
      a * (z e - Parisi.PP.zeroPins B z e) := by
  have hσ' : ∀ x ∈ B, σ x = true := mem_pin_iff.1 hσ
  rcases e with x | e
  · by_cases hx : x ∈ B
    · have hs : σ x = true := hσ' x hx
      simp [Parisi.PP.zeroPins, Parisi.feature, Parisi.sign, hx, hs]
    · simp [Parisi.PP.zeroPins, hx]
  · simp [Parisi.PP.zeroPins]

private theorem energy_sub {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (K : Parisi.Profile (Parisi.Torus d L))
    (B : Finset (Parisi.Torus d L)) (z : Parisi.Noise (Parisi.Torus d L))
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.amplitudeEnergy (Parisi.amplitudes p K) z σ -
      Parisi.amplitudeEnergy (Parisi.amplitudes p K) (Parisi.PP.zeroPins B z) σ =
    Parisi.amplitudeEnergy (Parisi.amplitudes p K)
      (fun e => z e - Parisi.PP.zeroPins B z e) σ := by
  unfold Parisi.amplitudeEnergy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only
  ring

private theorem energy_const {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (K : Parisi.Profile (Parisi.Torus d L))
    (B : Finset (Parisi.Torus d L)) (z : Parisi.Noise (Parisi.Torus d L))
    (σ : Parisi.Spin (Parisi.Torus d L)) (hσ : σ ∈ Parisi.pinEvent B) :
    Parisi.amplitudeEnergy (Parisi.amplitudes p K)
      (fun e => z e - Parisi.PP.zeroPins B z e) σ =
    Parisi.amplitudeEnergy (Parisi.amplitudes p K)
      (fun e => z e - Parisi.PP.zeroPins B z e) (fun _ => true) := by
  have hone : (fun _ : Parisi.Torus d L => true) ∈ Parisi.pinEvent B :=
    mem_pin_iff.2 fun _ _ => rfl
  unfold Parisi.amplitudeEnergy
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only
  rw [column_pin B _ z σ hσ e, column_pin B _ z _ hone e]

public theorem PPNZeroShift : Parisi.PPNZeroShiftStatement := by
  intro p i d L B env
  refine ⟨Parisi.amplitudeEnergy (Parisi.amplitudes p (Parisi.torusK d L))
      (fun e => env.1 e - Parisi.PP.zeroPins B env.1 e) (fun _ => true), fun σ hσ => ?_⟩
  have h1 := energy_sub p (Parisi.torusK d L) B env.1 σ
  have h2 := energy_const p (Parisi.torusK d L) B env.1 σ hσ
  simp only [Parisi.PP.zeroH, Parisi.Spatial.auxSpin, Parisi.profileEnergy]
  linarith [h1, h2]

end Parisi.PinProducts.Proofs
