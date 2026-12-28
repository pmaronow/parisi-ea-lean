module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private theorem matrix_cons_eq {d : Dim} {L : Side} (f : Factor d L) (M : Chain d L)
    (ρ : Config d L) :
    matrix (f :: M) ρ = Parisi.Spatial.mul (factorValue false ρ f) (matrix M ρ) :=
  rfl

private theorem factorValue_first {d : Dim} {L : Side} (hForm : Parisi.csFormBoundStatement)
    (n R : ℕ) (f : Factor d L) (hf : ∀ C : Form d L, Factor.mult C = f → C.Small n R)
    (σ τ : Config d L) (hστ : ∀ a < n, σ a = τ a) :
    factorValue false σ f = factorValue false τ f := by
  cases f with
  | conv s => rfl
  | mult C =>
    have hV : C.Valid n R := And.left (hf C rfl)
    have hv : C.value σ = C.value τ :=
      funext fun x => (hForm n R C hV).2.2 x σ τ hστ
    show Parisi.Spatial.diag (C.value σ) = Parisi.Spatial.diag (C.value τ)
    rw [hv]

private theorem matrix_first_aux {d : Dim} {L : Side} (hForm : Parisi.csFormBoundStatement)
    (n R : ℕ) (r : Torus d L) (J : Chain d L) :
    chainOK J r n R → ∀ σ τ : Config d L, (∀ a < n, σ a = τ a) → matrix J σ = matrix J τ := by
  induction J with
  | nil =>
    intro _ σ τ _
    rfl
  | cons f J ih =>
    intro hJ σ τ hστ
    have hTail : chainOK J r n R := fun C hC => hJ C (List.mem_cons_of_mem _ hC)
    have hHead : ∀ C : Form d L, Factor.mult C = f → C.Small n R := by
      intro C hC
      subst hC
      exact And.left (hJ C (by simp))
    rw [matrix_cons_eq, matrix_cons_eq,
      factorValue_first hForm n R f hHead σ τ hστ, ih hTail σ τ hστ]

public theorem csFirstMatrix : Parisi.csFirstMatrixStatement := by
  unfold Parisi.csFirstMatrixStatement
  intro hForm d L J r n R hJ σ τ hστ
  exact matrix_first_aux hForm n R r J hJ σ τ hστ

end Parisi.ColumnSwap.Proofs
