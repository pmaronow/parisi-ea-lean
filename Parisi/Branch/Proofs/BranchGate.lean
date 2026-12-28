module
public import Parisi.Branch.Statements.Density

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

public theorem BranchGate : Parisi.BranchGateStatement := by
  intro n v h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  have hrest : (∏ j : Fin m, gate (j.succ : Fin (m + 1)).val (v j.succ)) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    simp [gate]
  rw [hrest, mul_one]
  by_cases hv : v 0 = true <;> simp [gate, hv]

end Parisi.Branch.Proofs
