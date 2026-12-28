module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private lemma matrix_eq_of_agree {d : Dim} {L : Side} {n R : ℕ}
    (hForm : Parisi.oiFormFirstStatement) (r : Torus d L) (J : Chain d L)
    (hJ : chainOK J r n R) (σ τ : Config d L) (hστ : ∀ i < n, σ i = τ i) :
    matrix J σ = matrix J τ := by
  induction J with
  | nil => rfl
  | cons f J ih =>
    have hTail : chainOK J r n R := fun C hC => hJ C (by simp [hC])
    have hHead : factorValue false σ f = factorValue false τ f := by
      cases f with
      | conv s => rfl
      | mult C =>
        have hC : C.Small n R := (hJ C (by simp)).1
        have hV : C.Valid n R := (show C.Valid n R ∧ C.mass ≤ 1 from hC).1
        have hFirst : FieldFirst n C.value := hForm d L C n R hV
        have hval : C.value σ = C.value τ := funext fun x => hFirst x σ τ hστ
        show diag (C.value σ) = diag (C.value τ)
        rw [hval]
    show mul (factorValue false σ f) (matrix J σ) = mul (factorValue false τ f) (matrix J τ)
    rw [hHead, ih hTail]

public theorem OiTChainFirst : Parisi.oiTChainFirstStatement := by
  unfold Parisi.oiTChainFirstStatement
  intro hForm d L J r n R F hJ hF
  unfold FieldFirst at hF ⊢
  intro x
  unfold First
  intro σ τ hστ
  have hM : matrix J σ = matrix J τ := matrix_eq_of_agree hForm r J hJ σ τ hστ
  have hFv : F σ = F τ := funext fun y => hF y σ τ hστ
  show act (matrix J σ) (F σ) x = act (matrix J τ) (F τ) x
  rw [hM, hFv]

end Parisi.OddIteration.Proofs
