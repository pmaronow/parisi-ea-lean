module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem matrix_congr_of_chainOK
    (hF : ∀ (U : Form d L) (m S : ℕ), U.Valid m S → FieldFirst m U.value)
    (r : Torus d L) (n R : ℕ) :
    ∀ (J : Chain d L), chainOK J r n R →
      ∀ σ τ : Config d L, (∀ i < n, σ i = τ i) →
        Parisi.Spatial.matrix J σ false = Parisi.Spatial.matrix J τ false := by
  intro J
  induction J with
  | nil =>
    intro _ σ τ _
    rfl
  | cons f J ih =>
    intro hJ σ τ hστ
    have hTail : chainOK J r n R := fun C hC =>
      hJ C (List.mem_cons.mpr (Or.inr hC))
    have hIH : Parisi.Spatial.matrix J σ false = Parisi.Spatial.matrix J τ false :=
      ih hTail σ τ hστ
    cases f with
    | conv s =>
      show Parisi.Spatial.mul (Parisi.Spatial.convolve s false) (Parisi.Spatial.matrix J σ false)
          = Parisi.Spatial.mul (Parisi.Spatial.convolve s false) (Parisi.Spatial.matrix J τ false)
      rw [hIH]
    | mult C =>
      have hC : C.Valid n R :=
        ((hJ C (List.mem_cons.mpr (Or.inl rfl))).1).1
      have hval : C.value σ = C.value τ := by
        funext x
        exact hF C n R hC x σ τ hστ
      show Parisi.Spatial.mul (Parisi.Spatial.diag (C.value σ)) (Parisi.Spatial.matrix J σ false)
          = Parisi.Spatial.mul (Parisi.Spatial.diag (C.value τ)) (Parisi.Spatial.matrix J τ false)
      rw [hIH, hval]

public theorem TayChainFirst : Parisi.TayChainFirstStatement := by
  intro d L hF J r n R hJ x y σ τ hστ
  exact congrFun (congrFun (matrix_congr_of_chainOK hF r n R J hJ σ τ hστ) x) y

end Parisi.TaylorExpansion.Proofs
