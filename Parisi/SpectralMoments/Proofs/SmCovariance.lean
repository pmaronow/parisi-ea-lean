module
public import Parisi.SpectralMoments.Statements.Symmetry

namespace Parisi.SpectralMoments.Proofs

private theorem firstTwo_overlap {d : Parisi.Dim} {L : Parisi.Side}
    (F : Parisi.Spatial.Vec d L → ℝ) :
    Parisi.Spatial.First 2 (fun σ : Parisi.Spatial.Config d L => F (Parisi.u σ 0 1)) := by
  unfold Parisi.Spatial.First
  intro σ τ h
  have h0 : σ 0 = τ 0 := h 0 (by norm_num)
  have h1 : σ 1 = τ 1 := h 1 (by norm_num)
  have hu : Parisi.u σ 0 1 = Parisi.u τ 0 1 := by
    funext x
    simp only [Parisi.u, h0, h1]
  show F (Parisi.u σ 0 1) = F (Parisi.u τ 0 1)
  rw [hu]

public theorem SmCovariance : Parisi.SmCovarianceStatement := by
  intro p d L i haux U hU hdist F
  obtain ⟨_, _, _, _, _, _, _, hlast⟩ := haux
  have key := hlast i ∅ 2 (fun σ => F (Parisi.u σ 0 1)) (firstTwo_overlap F)
    (Equiv.ofBijective U hU) hdist
  rw [Finset.image_empty] at key
  unfold Parisi.smEval
  refine Eq.trans ?_ key
  rfl

end Parisi.SpectralMoments.Proofs
