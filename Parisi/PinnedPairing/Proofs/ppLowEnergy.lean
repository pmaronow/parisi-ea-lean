module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

public theorem ppLowEnergy : Parisi.ppLowEnergyStatement := by
  intro d L hSF hGrad hDiff hU
  unfold Parisi.Spatial.SpectrumFacts at hSF
  obtain ⟨⟨_, hEtaLt⟩, _, _, _, _, _, _, _, _, hOpB, _, _⟩ := hSF
  unfold Parisi.ppEnergy
  intro σ
  have hX := hOpB.2 (Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ)
  have hS : Parisi.Spatial.sizeSq (Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ)
      ≤ 4 * Parisi.Spatial.sizeSq (Parisi.u σ 0 1) :=
    hDiff (Parisi.u σ 0 1)
  have hC : Parisi.Spatial.sizeSq (Parisi.u σ 0 1)
      = (Fintype.card (Parisi.Torus d L) : ℝ) := hU σ
  have hη0 : 0 ≤ Parisi.Spatial.eta d := hOpB.1
  have hcard : (0 : ℝ) ≤ (Fintype.card (Parisi.Torus d L) : ℝ) := Nat.cast_nonneg _
  rw [hC] at hS
  have hη2 : 4 * Parisi.Spatial.eta d ^ 2 ≤ 1 := by
    nlinarith
  have h4 : Parisi.Spatial.eta d ^ 2 * Parisi.Spatial.sizeSq
      (Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ)
      ≤ Parisi.Spatial.eta d ^ 2 * (4 * (Fintype.card (Parisi.Torus d L) : ℝ)) :=
    mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  have h5 : 4 * Parisi.Spatial.eta d ^ 2 * (Fintype.card (Parisi.Torus d L) : ℝ)
      ≤ 1 * (Fintype.card (Parisi.Torus d L) : ℝ) :=
    mul_le_mul_of_nonneg_right hη2 hcard
  rw [hGrad σ]
  nlinarith [hX, h4, h5]

end Parisi.PinnedPairing.Proofs
