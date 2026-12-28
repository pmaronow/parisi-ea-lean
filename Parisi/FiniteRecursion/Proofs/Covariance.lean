module
public import Parisi.FiniteRecursion.Statements.Rows

namespace Parisi.FiniteRecursion.Proofs

open Parisi.FiniteRecursion Parisi.Cascade

variable {r : ℕ}

private lemma signed_one_val : (Parisi.signed 1).val = 1 := by
  unfold Parisi.signed
  rw [Set.projIcc_right]

private lemma leafArray_diag (q : Fin (r+1) → UnitQ) (α : ℕ → Branches r) (i : ℕ) :
    (leafArray q α i i).val = 1 := by
  unfold leafArray
  simp only [↓reduceIte]
  exact signed_one_val

private lemma leafArray_off (hDepth : DepthStatement) (q : Fin (r+1) → UnitQ)
    (hq : StrictMono q) (α : ℕ → Branches r) (i k : ℕ) (hik : i ≠ k) :
    (leafArray q α i k).val = depthValue q (α i) (α k) := by
  unfold leafArray
  simp only [hik, ↓reduceIte]
  exact (hDepth r q hq (α i) (α k)).2.2

private lemma depth_diag (hDepth : DepthStatement) (q : Fin (r+1) → UnitQ)
    (hq : StrictMono q) (a : Branches r) :
    depthValue q a a = (q (Fin.last r)).val :=
  (hDepth r q hq a a).2.1

public theorem Covariance : Parisi.FiniteRecursion.CovarianceStatement := by
  intro hDepth hRow hGap p r n q hq α j k
  rw [hRow hGap p r n q hq (leading n α) j k]
  have hlead : ∀ i l : Fin n, depthValue q (leading n α i) (leading n α l)
      = depthValue q (α i.val) (α l.val) := fun _ _ => rfl
  rw [hlead j k]
  by_cases hjk : j = k
  · have hk : k.val = j.val := by rw [hjk]
    simp only [hjk, ↓reduceIte]
    rw [hk, leafArray_diag, depth_diag hDepth q hq (α j.val)]
    unfold lastVar
    ring
  · have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    simp only [hjk, ↓reduceIte, add_zero]
    rw [leafArray_off hDepth q hq α j.val k.val hne]

end Parisi.FiniteRecursion.Proofs
