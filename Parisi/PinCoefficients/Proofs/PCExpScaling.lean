module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.Spatial Parisi.PC

variable {d : Dim} {L : Side}

private lemma tau_nonneg_aux (d : Dim) : 0 ≤ tau d :=
  (Real.exp_pos _).le

private lemma field_nonneg_aux (p : Parameters) (B : Finset (Torus d L)) (e : Env d L)
    (x : B) : 0 ≤ field p B e x := by
  unfold field
  exact (Real.exp_pos _).le

private lemma capH_nonneg_aux (p : Parameters) (B : Finset (Torus d L)) (k : ℕ)
    (e : Env d L) : 0 ≤ capH p B k e := by
  unfold capH
  apply Finset.sum_nonneg
  intro A _
  apply pow_nonneg
  apply Finset.prod_nonneg
  intro x _
  split_ifs
  · exact field_nonneg_aux p B e x
  · exact zero_le_one

private lemma expScale_nonneg_aux (d : Dim) (b q : ℕ) : 0 ≤ expScale d b q := by
  unfold expScale
  split_ifs
  · exact le_refl _
  · exact pow_nonneg (mul_nonneg (tau_nonneg_aux d) (by positivity)) _

private lemma mono_field_nonneg_aux (p : Parameters) (B : Finset (Torus d L))
    {j : ℕ} (A : Finset (Torus d L)) (D : ExpList B j) (e : Env d L) :
    0 ≤ mono (expIdx B A D) (field p B e) := by
  unfold mono
  apply Finset.prod_nonneg
  intro x _
  exact pow_nonneg (field_nonneg_aux p B e x) _

public theorem PCExpScaling : Parisi.PCExpScalingStatement := by
  intro p d L B e q y hτ hmono hprod hmax
  have ha0 : 0 ≤ tau d * ((B.card : ℝ) + 1) :=
    mul_nonneg (tau_nonneg_aux d) (by positivity)
  refine ⟨mul_nonneg (expScale_nonneg_aux d B.card q) (capH_nonneg_aux p B (q+1) e), ?_⟩
  intro j A hA hslots D hdeg
  by_cases hB : B.card = 0
  · exfalso
    have hE : IsEmpty B :=
      Fintype.card_eq_zero_iff.mp (by rw [Fintype.card_coe]; exact hB)
    have hz : ∑ x, expIdx B A D x = 0 :=
      Finset.sum_eq_zero (fun x _ => (IsEmpty.false x).elim)
    rw [hz] at hdeg
    exact Nat.not_lt_zero _ hdeg
  · have hexp : expScale d B.card q = (tau d * ((B.card : ℝ) + 1)) ^ (q + 1) := by
      unfold expScale
      simp [hB]
    have hq : q + 1 ≤ ∑ x, expIdx B A D x := hdeg
    have hpow : (tau d * ((B.card : ℝ) + 1)) ^ (∑ x, expIdx B A D x)
        ≤ (tau d * ((B.card : ℝ) + 1)) ^ (q + 1) :=
      pow_le_pow_of_le_one ha0 hτ hq
    have hcap : expPart B (field p B e) A * ∏ l, expPart B (field p B e) (D l).val
        ≤ capH p B (q + 1) e :=
      hmax j A hA hslots D
    rw [hexp]
    calc |mono (expIdx B A D) (expPoint p B e y)|
        ≤ (tau d * ((B.card : ℝ) + 1)) ^ (∑ x, expIdx B A D x)
            * mono (expIdx B A D) (field p B e) := hmono (expIdx B A D)
      _ ≤ (tau d * ((B.card : ℝ) + 1)) ^ (q + 1)
            * mono (expIdx B A D) (field p B e) :=
          mul_le_mul_of_nonneg_right hpow (mono_field_nonneg_aux p B A D e)
      _ = (tau d * ((B.card : ℝ) + 1)) ^ (q + 1)
            * (expPart B (field p B e) A * ∏ l, expPart B (field p B e) (D l).val) := by
          rw [hprod j A D]
      _ ≤ (tau d * ((B.card : ℝ) + 1)) ^ (q + 1) * capH p B (q + 1) e :=
          mul_le_mul_of_nonneg_left hcap (pow_nonneg ha0 _)

end Parisi.PinCoefficients.Proofs
