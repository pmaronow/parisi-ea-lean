module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.PC

private lemma log_tau (d : Dim) : Real.log (tau d) = -(Real.log (d.val : ℝ)) ^ 2 := by
  unfold tau
  exact Real.log_exp _

private lemma sq_log_le (d : Dim) {u : ℝ} (hu0 : tau d ≤ u) (hu1 : u ≤ 1) :
    (Real.log u) ^ 2 ≤ (Real.log (d.val : ℝ)) ^ 4 := by
  have hτ : 0 < tau d := Real.exp_pos _
  have hup : 0 < u := lt_of_lt_of_le hτ hu0
  have h1 : Real.log u ≤ 0 := Real.log_nonpos hup.le hu1
  have h2 : Real.log (tau d) ≤ Real.log u := Real.log_le_log hτ hu0
  rw [log_tau] at h2
  have h3 : (Real.log u) ^ 2 ≤ ((Real.log (d.val : ℝ)) ^ 2) ^ 2 :=
    sq_le_sq' (by linarith) (by nlinarith [sq_nonneg (Real.log (d.val : ℝ))])
  have h4 : ((Real.log (d.val : ℝ)) ^ 2) ^ 2 = (Real.log (d.val : ℝ)) ^ 4 := by ring
  linarith

private lemma site_le {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (y : B → ℝ) (hB : tau d * ((B.card : ℝ) + 1) ≤ 1)
    (hy : ∀ x, 1 ≤ y x ∧ y x ≤ (B.card : ℝ) + 1) (x : Torus d L) :
    scaleAt p B y (Sum.inl x) ^ 2 ≤
      if x ∈ B then (Real.log (d.val : ℝ)) ^ 4 / (4 * p.γ) else 0 := by
  by_cases hx : x ∈ B
  · have hs : scaleAt p B y (Sum.inl x) =
        -(Real.log (tau d * y ⟨x, hx⟩)) / (2 * Real.sqrt p.γ) := by
      simp [scaleAt, hx]
    rw [hs]
    simp only [hx, ↓reduceIte]
    have hτ : 0 < tau d := Real.exp_pos _
    have hy' := hy ⟨x, hx⟩
    have hu0 : tau d ≤ tau d * y ⟨x, hx⟩ := le_mul_of_one_le_right hτ.le hy'.1
    have hu1 : tau d * y ⟨x, hx⟩ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hy'.2 hτ.le) hB
    have hsq : (2 * Real.sqrt p.γ) ^ 2 = 4 * p.γ := by
      rw [mul_pow, Real.sq_sqrt p.hγ.le]
      norm_num
    rw [div_pow, neg_sq, hsq]
    have hγ4 : 0 < 4 * p.γ := by linarith [p.hγ]
    exact div_le_div_of_nonneg_right (sq_log_le d hu0 hu1) hγ4.le
  · have hs : scaleAt p B y (Sum.inl x) = 0 := by
      simp [scaleAt, hx]
    rw [hs]
    simp only [hx, ↓reduceIte]
    norm_num

public theorem PCGridScale : Parisi.PCGridScaleStatement := by
  intro p d L B y hB hy
  rw [Fintype.sum_sum_type]
  have hinr : ∑ e : Edge (Torus d L), scaleAt p B y (Sum.inr e) ^ 2 = 0 := by
    simp [scaleAt]
  rw [hinr, add_zero]
  calc ∑ x : Torus d L, scaleAt p B y (Sum.inl x) ^ 2
      ≤ ∑ x : Torus d L,
          (if x ∈ B then (Real.log (d.val : ℝ)) ^ 4 / (4 * p.γ) else 0) :=
        Finset.sum_le_sum fun x _ => site_le p B y hB hy x
    _ = ∑ x ∈ B, (Real.log (d.val : ℝ)) ^ 4 / (4 * p.γ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (B.card : ℝ) * (Real.log (d.val : ℝ)) ^ 4 / (4 * p.γ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end Parisi.PinCoefficients.Proofs
