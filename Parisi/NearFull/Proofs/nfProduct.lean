module
public import Parisi.NearFull.Statements.Factor

namespace Parisi.NearFull.Proofs

public theorem nfProduct : Parisi.nfProductStatement := by
  intro hK U W V _ _ _ _ _ _ e H F G hsplit hpart
  unfold Parisi.Contracts.SpinKernelStatement at hK
  obtain ⟨hS, -, -, -⟩ := hK
  unfold Parisi.nfEnergySplit at hsplit
  unfold Parisi.nfProduct
  intro σ
  obtain ⟨hZH, -, hBH, -, -⟩ := hS V H
  obtain ⟨hZF, -, hBF, -, -⟩ := hS U F
  obtain ⟨hZG, -, hBG, -, -⟩ := hS W G
  have hHσ := hBH σ
  have hFσ := hBF (σ ∘ Parisi.nfLeft e)
  have hGσ := hBG (σ ∘ Parisi.nfRight e)
  rw [hHσ, hFσ, hGσ, hpart, hsplit σ, Real.exp_add, div_mul_div_comm]

end Parisi.NearFull.Proofs
