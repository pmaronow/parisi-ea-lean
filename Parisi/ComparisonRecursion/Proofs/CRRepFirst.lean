module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

private theorem move_zero_agree {d : Dim} {L : Side} (n : ℕ) (σ τ : Spatial.Config d L)
    (h : ∀ i < n, σ i = τ i) :
    ∀ i < n, ∀ x : Torus d L, Spatial.move σ 0 i x = Spatial.move τ 0 i x := by
  intro i hi x
  simp only [Spatial.move, zero_add]
  rw [h i hi]

public theorem CRRepFirst : Parisi.CRRepFirstStatement := by
  unfold Parisi.CRRepFirstStatement
  intro d L n v R a F h σ τ hστ
  unfold Parisi.crRep at h
  obtain ⟨G, hV, _, _, hG⟩ := h
  unfold Parisi.Spatial.Form.Valid at hV
  rw [← hG σ, ← hG τ]
  dsimp only [Parisi.Spatial.Form.value]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro A hA
  obtain ⟨_, hAt, _, _⟩ := hV A hA
  rw [hAt (Spatial.move σ 0) (Spatial.move τ 0)
    (fun i hi _ _ => move_zero_agree n σ τ hστ i hi _)]

end Parisi.ComparisonRecursion.Proofs
