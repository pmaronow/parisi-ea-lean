module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private theorem act_deltaMat_sub (F : Field d L) (b s : Torus d L) (σ : Config d L)
    (A B : Mat d L) (v : Vec d L) (x : Torus d L) :
    act (deltaMat F b s σ A) v x - act (deltaMat F b s σ B) v x
      = act (deltaMat F b s σ (A - B)) v x := by
  unfold act
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold deltaMat
  simp only [Pi.sub_apply]
  ring

private theorem abs_act_row_le (M : Mat d L) (v : Vec d L) (a : ℝ) (x : Torus d L)
    (hv : ∀ y, |v y| ≤ 1) (hM : ∑ y, |M x y| ≤ a) :
    |act M v x| ≤ a := by
  show |∑ y, M x y * v y| ≤ a
  calc |∑ y, M x y * v y| ≤ ∑ y, |M x y * v y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, |M x y| * |v y| := by simp only [abs_mul]
    _ ≤ ∑ y, |M x y| :=
        Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (abs_nonneg _) (hv y)
    _ ≤ a := hM

public theorem csRowError : Parisi.csRowErrorStatement := by
  unfold Parisi.csRowErrorStatement
  intro d L F ψ Q b s a hψ hsum σ x
  have hdiff : action F Q ψ b s false σ x - action F Q ψ b s true σ x
      = act (deltaMat F.value b s σ (shifted Q b s σ false - shifted Q b s σ true))
          (ψ.value σ) x :=
    act_deltaMat_sub F.value b s σ _ _ (ψ.value σ) x
  rw [hdiff]
  exact abs_act_row_le _ (ψ.value σ) a x (fun y => hψ σ y) ((hsum σ).1 x)

end Parisi.ColumnSwap.Proofs
