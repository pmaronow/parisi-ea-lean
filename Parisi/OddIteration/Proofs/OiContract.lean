module
public import Parisi.OddIteration.Statements.Pinned

namespace Parisi.OddIteration.Proofs

public theorem OiContract : Parisi.oiContractStatement := by
  intro P c q z hP hc hq0 hq1 hz

  have hs := hP.2.2 c 0 q z (fun _ => 0) hc (le_refl 0) hz hP.1

  have habs : |q| = q := abs_of_nonneg hq0
  have hnn : 0 ≤ |q| * c + 0 := by
    rw [habs]; simpa using mul_nonneg hq0 hc
  have hle : |q| * c + 0 ≤ c := by
    rw [habs, add_zero]; exact mul_le_of_le_one_left hc hq1
  have key := hP.2.1 (|q| * c + 0) c _ hnn hle hs
  have e : (fun i => q * z i + (fun _ => (0:ℝ)) i) = fun i => q * z i := by
    funext i
    simp
  rw [e] at key
  exact key

end Parisi.OddIteration.Proofs
