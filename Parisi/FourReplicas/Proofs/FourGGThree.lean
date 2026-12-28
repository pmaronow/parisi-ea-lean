module
public import Parisi.FourReplicas.Statements.Pivot

namespace Parisi.FourReplicas.Proofs

private theorem testBlock_cont (f : C(Parisi.Signed, ℝ)) :
    Continuous (fun B : Parisi.Block 1 3 => f (B 1 2)) :=
  f.continuous.comp ((continuous_apply (2 : Fin 3)).comp (continuous_apply (1 : Fin 3)))

private noncomputable def testBlock (f : C(Parisi.Signed, ℝ)) : C(Parisi.Block 1 3, ℝ) :=
  ⟨fun B => f (B 1 2), testBlock_cont f⟩

private theorem testBlock_apply (f : C(Parisi.Signed, ℝ)) (R : Parisi.Arr) :
    testBlock f (Parisi.block 3 R) = f (R 1 2) :=
  rfl

private theorem Ico_one_three : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by
  ext i
  simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
  omega

public theorem FourGGThree : Parisi.FourGGThreeStatement := by
  intro Λ hGG f
  have h := hGG 3 (by norm_num) (testBlock f) f
  rw [Ico_one_three, Finset.sum_pair (by norm_num)] at h
  simp only [testBlock_apply, Nat.cast_ofNat] at h
  linarith

end Parisi.FourReplicas.Proofs
