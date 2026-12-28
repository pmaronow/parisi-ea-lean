module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

private lemma gcOut_congr_of_slots {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (σ τ : Parisi.Spatial.Config d L)
    (h : ∀ i < 2, ∀ x ∈ Bᶜ, σ i x = τ i x) :
    Parisi.gcOut B σ = Parisi.gcOut B τ := by
  show ∑ y ∈ Bᶜ, Parisi.gcRow d L y * Parisi.u σ 0 1 y
      = ∑ y ∈ Bᶜ, Parisi.gcRow d L y * Parisi.u τ 0 1 y
  refine Finset.sum_congr rfl fun y hy => ?_
  have h0 : σ 0 y = τ 0 y := h 0 (by norm_num) y hy
  have h1 : σ 1 y = τ 1 y := h 1 (by norm_num) y hy
  show Parisi.gcRow d L y * (Parisi.sign (σ 0 y) * Parisi.sign (σ 1 y))
      = Parisi.gcRow d L y * (Parisi.sign (τ 0 y) * Parisi.sign (τ 1 y))
  rw [h0, h1]

public theorem gcExterior : Parisi.gcExteriorStatement := by
  unfold Parisi.gcExteriorStatement
  intro d L B
  unfold Parisi.Spatial.eligible Parisi.Spatial.First Parisi.Spatial.AtSites
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ h
    have hB : ∀ i < 2, ∀ x ∈ Bᶜ, σ i x = τ i x :=
      fun i hi x _ => congrFun (h i hi) x
    show Parisi.gcOut B σ ^ 2 = Parisi.gcOut B τ ^ 2
    rw [gcOut_congr_of_slots B σ τ hB]
  · intro σ
    show 0 ≤ Parisi.gcOut B σ ^ 2
    exact sq_nonneg _
  · intro σ τ h
    show Parisi.gcOut B σ ^ 2 = Parisi.gcOut B τ ^ 2
    rw [gcOut_congr_of_slots B σ τ h]

end Parisi.GrowingComparison.Proofs
