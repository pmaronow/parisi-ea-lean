module
public import Parisi.PinCoefficients.Statements.Selector

namespace Parisi.PinCoefficients.Proofs

open Parisi

private theorem pcAction_diag {ι : Type} [Fintype ι] (α : ι → ℕ)
    (hOne : PCOneDiffStatement) :
    ∏ x, ∑ v ∈ Finset.range (α x + 1), PC.weight (α x) v * (1 + (v:ℝ)) ^ (α x) =
      ∏ x, ((α x).factorial : ℝ) := by
  apply Finset.prod_congr rfl
  intro x _
  rw [hOne (α x) (α x) le_rfl]
  simp

private theorem pcAction_offdiag {ι : Type} [Fintype ι] (α β : ι → ℕ)
    (hOne : PCOneDiffStatement) (x : ι) (hx : β x < α x) :
    ∏ y, ∑ v ∈ Finset.range (α y + 1), PC.weight (α y) v * (1 + (v:ℝ)) ^ (β y) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ x)
  rw [hOne (α x) (β x) hx.le]
  simp [hx.ne]

public theorem PCAction : Parisi.PCActionStatement := by
  unfold Parisi.PCActionStatement
  intro hOne hTensor hBox ι _ α β hβ
  rw [hTensor ι α β]
  by_cases h : β = α
  · subst h
    simp only [↓reduceIte]
    exact pcAction_diag _ hOne
  · simp only [h, ↓reduceIte]
    obtain ⟨x, hx⟩ := (hBox ι α (∑ y, α y) le_rfl).2.2 β hβ h
    exact pcAction_offdiag α β hOne x hx

end Parisi.PinCoefficients.Proofs
