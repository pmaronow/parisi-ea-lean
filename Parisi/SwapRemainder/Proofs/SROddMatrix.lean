module
public import Parisi.SwapRemainder.Statements.OddTools

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

private theorem srMatrix_congr {d : Dim} {L : Side} (n : ℕ) (σ τ : Config d L)
    (hστ : ∀ a < n, σ a = τ a) (J : Parisi.Spatial.Chain d L) :
    (∀ C, Parisi.Spatial.Factor.mult C ∈ J → FieldFirst n C.value) →
    matrix J σ false = matrix J τ false := by
  induction J with
  | nil => intro _; rfl
  | cons f J ih =>
    intro hJ
    have ih' := ih (fun C hC => hJ C (List.mem_cons.2 (Or.inr hC)))
    have hf : factorValue false σ f = factorValue false τ f := by
      cases f with
      | conv s => rfl
      | mult C =>
        have hC : FieldFirst n C.value := hJ C (List.mem_cons.2 (Or.inl rfl))
        have hval : C.value σ = C.value τ := funext fun x => hC x σ τ hστ
        show diag (C.value σ) = diag (C.value τ)
        rw [hval]
    show mul (factorValue false σ f) (matrix J σ false) =
      mul (factorValue false τ f) (matrix J τ false)
    rw [hf, ih']

public theorem SROddMatrix : Parisi.SROddMatrixStatement := by
  unfold Parisi.SROddMatrixStatement
  intro d L J n hJ x y
  unfold Parisi.Spatial.First
  intro σ τ hστ
  exact congrFun (congrFun (srMatrix_congr n σ τ hστ J hJ) x) y

end Parisi.SwapRemainder.Proofs
