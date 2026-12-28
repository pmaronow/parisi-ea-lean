module
public import Parisi.NearFull.Statements.Increment

namespace Parisi.NearFull.Proofs

public theorem nfTraceRow : Parisi.nfTraceRowStatement := by
  intro p V _ _ K α s
  dsimp only
  intro hpair
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · calc Parisi.nfTraceRow p (Parisi.Local.restored K α s) i.val
        = ∑ j : V, (if j ∈ s then
            K i.val j / α * Parisi.Local.pairQ p (Parisi.Local.restored K α s) i.val j else 0) := by
          unfold Parisi.nfTraceRow
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ s
          · simp [Parisi.Local.restored, hj, i.property]
          · simp [Parisi.Local.restored, hj]
      _ = ∑ j ∈ s, K i.val j / α * Parisi.Local.pairQ p (Parisi.Local.restored K α s) i.val j :=
          Fintype.sum_ite_mem s (fun j => K i.val j / α * Parisi.Local.pairQ p (Parisi.Local.restored K α s) i.val j)
      _ = ∑ j : s, K i.val j.val / α * Parisi.Local.pairQ p (Parisi.Local.restored K α s) i.val j.val :=
          (Finset.sum_coe_sort s (fun j => K i.val j / α * Parisi.Local.pairQ p (Parisi.Local.restored K α s) i.val j)).symm
      _ = ∑ j : s, Parisi.Local.retained K α s i j * Parisi.Local.pairQ p (Parisi.Local.retained K α s) i j :=
          Finset.sum_congr rfl fun j _ => by
            simp only [Parisi.Local.retained, hpair i j]
      _ = Parisi.nfTraceRow p (Parisi.Local.retained K α s) i := rfl
  · unfold Parisi.nfTraceRow
    apply Finset.sum_eq_zero
    intro j _
    simp [Parisi.Local.restored, hi]

end Parisi.NearFull.Proofs
