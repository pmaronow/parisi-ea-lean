module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.Spatial

private lemma expNeg_allTrue {d : Dim} {L : Side} (B : Finset (Torus d L)) :
    Parisi.PC.expNeg B (fun _ => true) = ∅ := by
  unfold Parisi.PC.expNeg
  apply Finset.filter_eq_empty_iff.2
  intro x _ h
  simp at h

private lemma expZ_pos_of_all {d : Dim} {L : Side} (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (e : Env d L) :
    0 < Parisi.PC.expZ p i B e := by
  unfold Parisi.PC.expZ
  apply Finset.sum_pos'
  · intro σ _
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_refl _
  · refine ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    simp only [expNeg_allTrue, ↓reduceIte]
    exact Real.exp_pos _

private lemma numerator_eq_fiber {d : Dim} {L : Side} (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (F : Spin (Torus d L) → ℝ) (e : Env d L)
    (A : Finset (Torus d L)) :
    Parisi.Spatial.numerator p i B F e A =
      (∑ σ, if Parisi.PC.expNeg B σ = A then F σ * Real.exp (Parisi.PC.expH0 p i B e σ) else 0) /
        Parisi.PC.expZ p i B e := rfl

private lemma term_bound (P : Prop) [Decidable P] (f E : ℝ) (hf : |f| ≤ 1) (hE : 0 ≤ E) :
    |if P then f * E else 0| ≤ if P then 1 * E else 0 := by
  split_ifs
  · rw [abs_mul, abs_of_nonneg hE, one_mul]
    exact mul_le_of_le_one_left hE hf
  · simp

public theorem PCExpNorm : Parisi.PCExpNormStatement := by
  unfold Parisi.PCExpNormStatement
  intro p d L B i e
  dsimp only
  have hZ : 0 < Parisi.PC.expZ p i B e := expZ_pos_of_all p i B e
  refine ⟨hZ, ?_, ?_⟩
  · rw [numerator_eq_fiber]
    simp only [one_mul]
    exact div_self hZ.ne'
  · intro F hF A
    rw [numerator_eq_fiber, numerator_eq_fiber, abs_div, abs_of_pos hZ]
    apply div_le_div_of_nonneg_right _ hZ.le
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro σ _
    exact term_bound _ (F σ) _ (hF σ) (Real.exp_pos _).le

end Parisi.PinCoefficients.Proofs
