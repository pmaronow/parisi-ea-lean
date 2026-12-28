module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem factorValue_slots (n : ℕ) {σ τ : Config d L} (hστ : ∀ j < n, σ j = τ j)
    {f : Factor d L} (hf : ∀ C, Factor.mult C = f → FieldFirst n C.value) :
    factorValue false σ f = factorValue false τ f := by
  cases f with
  | conv s => rfl
  | mult C =>
    show diag (C.value σ) = diag (C.value τ)
    have hv : C.value σ = C.value τ := funext fun x => hf C rfl x σ τ hστ
    rw [hv]

private theorem matrix_slots_aux (n : ℕ) {σ τ : Config d L} (hστ : ∀ j < n, σ j = τ j) :
    ∀ J : Chain d L, (∀ C, Factor.mult C ∈ J → FieldFirst n C.value) →
      matrix J σ false = matrix J τ false
  | [], _ => rfl
  | f :: J, hJ => by
    have ih := matrix_slots_aux n hστ J (fun C hC => hJ C (by simp [hC]))
    have hf := factorValue_slots n hστ (f := f) (fun C hC => hJ C (by rw [hC]; simp))
    show mul (factorValue false σ f) (matrix J σ false)
      = mul (factorValue false τ f) (matrix J τ false)
    rw [hf, ih]

public theorem ppMatrixSlots : Parisi.ppMatrixSlotsStatement := by
  unfold Parisi.ppMatrixSlotsStatement
  intro d L J n hJ σ τ hστ
  exact matrix_slots_aux n hστ J hJ

end Parisi.PinnedPairing.Proofs
