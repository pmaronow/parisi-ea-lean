module
public import Parisi.OddExpansion.Statements.Finite

namespace Parisi.OddExpansion.Proofs

open Parisi.Spatial

private theorem matrix_congr_aux {d : Dim} {L : Side} (n : ℕ) (σ τ : Config d L)
    (hστ : ∀ a < n, σ a = τ a) (J : Chain d L) :
    (∀ G, Factor.mult G ∈ J → FieldFirst n G.value) →
    matrix J σ false = matrix J τ false := by
  induction J with
  | nil => intro _; rfl
  | cons f J ih =>
    intro hJ
    have ih' := ih (fun G hG => hJ G (List.mem_cons.2 (Or.inr hG)))
    have hf : factorValue false σ f = factorValue false τ f := by
      cases f with
      | conv s => rfl
      | mult G =>
        have hG : FieldFirst n G.value := hJ G (List.mem_cons.2 (Or.inl rfl))
        have hval : G.value σ = G.value τ := funext fun x => hG x σ τ hστ
        show diag (G.value σ) = diag (G.value τ)
        rw [hval]
    show mul (factorValue false σ f) (matrix J σ false) =
      mul (factorValue false τ f) (matrix J τ false)
    rw [hf, ih']

public theorem oeMatrixFirst : Parisi.oeMatrixFirstStatement := by
  unfold Parisi.oeMatrixFirstStatement
  intro d L J n hJ σ τ hστ
  exact matrix_congr_aux n σ τ hστ J hJ

end Parisi.OddExpansion.Proofs
