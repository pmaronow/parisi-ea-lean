module
public import Parisi.FourReplicas.Statements.Pivot

namespace Parisi.FourReplicas.Proofs

open MeasureTheory Parisi Parisi.Main

private def pivotTest (f : C(Signed, ℝ)) : C(Block 1 2, ℝ) :=
  ⟨fun B => f (B 0 1), f.continuous.comp ((continuous_apply 1).comp (continuous_apply 0))⟩

private lemma pivotTest_block (f : C(Signed, ℝ)) (R : Arr) :
    pivotTest f (Parisi.block 2 R) = f (R 0 1) := rfl

private lemma Ico_one_two : Finset.Ico (1 : ℕ) 2 = {1} := by
  ext i
  simp only [Finset.mem_Ico, Finset.mem_singleton]
  omega

private lemma share_eq (f : C(Signed, ℝ)) (R : Arr) :
    pairTest f .share R = f (R 0 1) * f (R 0 2) := rfl

private lemma same_eq (f : C(Signed, ℝ)) (R : Arr) :
    pairTest f .same R = f (R 0 1) * f (R 0 1) := rfl

public theorem FourGGTwo : Parisi.FourGGTwoStatement := by
  intro Λ hΛ f
  have h := hΛ 2 le_rfl (pivotTest f) f
  simp only [pivotTest_block, Ico_one_two, Finset.sum_singleton, Nat.cast_ofNat] at h
  have hsh : (∫ R, pairTest f .share R ∂Λ.toMeasure) =
      ∫ R, f (R 0 1) * f (R 0 2) ∂Λ.toMeasure := by
    simp only [share_eq]
  have hsame : (∫ R, pairTest f .same R ∂Λ.toMeasure) =
      ∫ R, f (R 0 1) * f (R 0 1) ∂Λ.toMeasure := by
    simp only [same_eq]
  rw [hsh, hsame, pow_two]
  linarith

end Parisi.FourReplicas.Proofs
