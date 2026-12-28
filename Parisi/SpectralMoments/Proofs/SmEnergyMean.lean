module
public import Parisi.SpectralMoments.Statements.Moments

namespace Parisi.SpectralMoments.Proofs

public theorem SmEnergyMean : Parisi.SmEnergyMeanStatement := by
  unfold Parisi.SmEnergyMeanStatement
  intro p d L i hF A s
  unfold Parisi.SmFinite at hF
  obtain ⟨w, -, -, hw⟩ := hF
  have hE : ∀ F, Parisi.smEval p i F = ∑ t, w t * F (Parisi.smOverlap t) :=
    fun F => hw 0 1 (by decide) F
  calc Parisi.smEval p i (fun v => Parisi.smEnergy A (Parisi.smMode v) s)
      = ∑ t, w t * ∑ k ∈ A, Parisi.smOsc k s * Parisi.smMode (Parisi.smOverlap t) k :=
        hE (fun v => Parisi.smEnergy A (Parisi.smMode v) s)
    _ = ∑ t, ∑ k ∈ A, Parisi.smOsc k s * (w t * Parisi.smMode (Parisi.smOverlap t) k) :=
        Finset.sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ A, ∑ t, Parisi.smOsc k s * (w t * Parisi.smMode (Parisi.smOverlap t) k) :=
        Finset.sum_comm
    _ = ∑ k ∈ A, Parisi.smOsc k s * Parisi.Spatial.density p i k :=
        Finset.sum_congr rfl fun k _ => by
          rw [show Parisi.Spatial.density p i k
                = ∑ t, w t * Parisi.smMode (Parisi.smOverlap t) k from
                hE (fun v => Parisi.smMode v k),
            Finset.mul_sum]
    _ = Parisi.smEnergy A (Parisi.Spatial.density p i) s := rfl

end Parisi.SpectralMoments.Proofs
