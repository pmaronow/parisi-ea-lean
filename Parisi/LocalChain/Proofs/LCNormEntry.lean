module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private lemma sq_entry_le_sizeSq {d : Dim} {L : Side} (M : Mat d L) (x y : Torus d L) :
    (M x y) ^ 2 ≤ sizeSq (M x) := by
  unfold sizeSq
  exact Finset.single_le_sum (f := fun z => (M x z) ^ 2)
    (fun z _ => sq_nonneg _) (Finset.mem_univ y)

public theorem LCNormEntry : Parisi.LCNormEntryStatement := by
  intro d L A a hA x y
  have h1 : (A x y) ^ 2 ≤ a ^ 2 :=
    le_trans (sq_entry_le_sizeSq A x y) (hA.2 x)
  exact abs_le_of_sq_le_sq h1 hA.1

end Parisi.LocalChain.Proofs

public theorem _root_.Parisi.LCNormEntry : Parisi.LCNormEntryStatement :=
  Parisi.LocalChain.Proofs.LCNormEntry
