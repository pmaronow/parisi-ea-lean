module
public import Parisi.RetentionIdentity.Statements.Transport

namespace Parisi.RetentionIdentity.Proofs

private def eraseEquiv {V : Type} [DecidableEq V] (s : Finset V) (i : s) :
    {j : s // j ≠ i} ≃ ↥(s.erase i.val) where
  toFun j := ⟨j.1.val, Finset.mem_erase.mpr
    ⟨fun h => j.2 (Subtype.ext h), j.1.property⟩⟩
  invFun w := ⟨⟨w.1, (Finset.mem_erase.mp w.2).2⟩,
    fun h => (Finset.mem_erase.mp w.2).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

public theorem riErasedStep : Parisi.riErasedStepStatement := by
  intro htrans p V _ _ K a s i
  exact (htrans {j : s // j ≠ i} ↥(s.erase i.val) p (eraseEquiv s i)
    (Parisi.Local.retained K a (s.erase i.val))).symm

end Parisi.RetentionIdentity.Proofs
