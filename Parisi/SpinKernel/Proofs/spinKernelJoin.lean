module
public import Parisi.SpinKernel.Statements.Finite

namespace Parisi.SpinKernel.Proofs

private theorem joinFixed_true_injective {V : Type} [DecidableEq V] (B : Finset V) :
    Function.Injective (Parisi.joinFixed B (fun _ => true)) := by
  intro τ τ' h
  funext x
  have hx := congrFun h x.val
  simp [Parisi.joinFixed, x.property] at hx
  exact hx

private theorem joinFixed_true_range {V : Type} [DecidableEq V] (B : Finset V) :
    Set.range (Parisi.joinFixed B (fun _ => true)) = Parisi.pinEvent B := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    simp only [Parisi.pinEvent, Set.mem_ofPred_eq]
    intro x hx
    simp [Parisi.joinFixed, hx]
  · intro hσ
    have hσ' : ∀ x ∈ B, σ x = true := hσ
    refine ⟨fun x => σ x.val, ?_⟩
    funext x
    by_cases hx : x ∈ B
    · simp [Parisi.joinFixed, hx]
      exact hσ' x hx
    · simp [Parisi.joinFixed, hx]

public theorem spinKernelJoin : Parisi.spinKernelJoinStatement := by
  unfold Parisi.spinKernelJoinStatement
  intro V _ B
  exact ⟨joinFixed_true_injective B, joinFixed_true_range B⟩

end Parisi.SpinKernel.Proofs
