module
public import Parisi.PinLikelihood.Statements.Pin

namespace Parisi.PinLikelihood.Proofs

private theorem plExtendTrue_mem {V : Type} [DecidableEq V] (B : Finset V)
    (τ : Parisi.Spin {x // x ∉ B}) :
    Parisi.joinFixed B (fun _ => true) τ ∈ Parisi.pinEvent B := by
  simp only [Parisi.pinEvent, Set.mem_ofPred_eq]
  intro x hx
  simp [Parisi.joinFixed, hx]

public theorem plPinnedConstant : Parisi.plPinnedConstantStatement := by
  intro hFixed hShift hSingle V _ _ H K B hEq
  have hFree : ∀ τ : Parisi.Spin {x // x ∉ B},
      (H ∘ Parisi.joinFixed B (fun _ => true)) τ =
        (K ∘ Parisi.joinFixed B (fun _ => true)) τ +
          (H (fun _ => true) - K (fun _ => true)) := by
    intro τ
    have h := hEq _ (plExtendTrue_mem B τ)
    show H (Parisi.joinFixed B (fun _ => true) τ) =
      K (Parisi.joinFixed B (fun _ => true) τ) + (H (fun _ => true) - K (fun _ => true))
    linarith
  have hLaw := hShift hSingle {x // x ∉ B}
    (H ∘ Parisi.joinFixed B (fun _ => true)) (K ∘ Parisi.joinFixed B (fun _ => true))
    (H (fun _ => true) - K (fun _ => true)) hFree
  rw [hFixed V H B, hFixed V K B, hLaw]

end Parisi.PinLikelihood.Proofs
