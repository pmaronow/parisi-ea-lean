module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

private theorem u_eq_of_agree {d : Parisi.Dim} {L : Parisi.Side}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < 2, σ i = τ i) :
    Parisi.u σ 0 1 = Parisi.u τ 0 1 := by
  have h0 : σ 0 = τ 0 := h 0 (by norm_num)
  have h1 : σ 1 = τ 1 := h 1 (by norm_num)
  funext x
  simp only [Parisi.u, h0, h1]

private theorem grad_agree {d : Parisi.Dim} {L : Parisi.Side}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < 2, σ i = τ i) :
    Parisi.Spatial.grad d L σ = Parisi.Spatial.grad d L τ := by
  have hu := u_eq_of_agree h
  simp only [Parisi.Spatial.grad, Parisi.Spatial.raw, hu]

private theorem gradLo_agree {d : Parisi.Dim} {L : Parisi.Side}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < 2, σ i = τ i) :
    Parisi.Spatial.gradLo d L σ = Parisi.Spatial.gradLo d L τ := by
  have hg := grad_agree h
  simp only [Parisi.Spatial.gradLo, hg]

private theorem gradHi_agree {d : Parisi.Dim} {L : Parisi.Side}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < 2, σ i = τ i) :
    Parisi.Spatial.gradHi d L σ = Parisi.Spatial.gradHi d L τ := by
  have hu := u_eq_of_agree h
  simp only [Parisi.Spatial.gradHi, Parisi.Spatial.highField, Parisi.Spatial.raw, hu]

public theorem gcFields : Parisi.gcFieldsStatement := by
  unfold Parisi.gcFieldsStatement Parisi.gcFieldsAtZero
  intro d L
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ h
    show Parisi.Spatial.grad d L σ 0 = Parisi.Spatial.grad d L τ 0
    rw [grad_agree h]
  · intro σ τ h
    show Parisi.Spatial.gradLo d L σ 0 = Parisi.Spatial.gradLo d L τ 0
    rw [gradLo_agree h]
  · intro σ τ h
    show Parisi.Spatial.gradHi d L σ 0 = Parisi.Spatial.gradHi d L τ 0
    rw [gradHi_agree h]

end Parisi.GrowingComparison.Proofs
