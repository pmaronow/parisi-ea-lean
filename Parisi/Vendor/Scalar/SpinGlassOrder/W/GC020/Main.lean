-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC020

open SpinGlass SpinGlass.BP.GC SpinGlass.BP.GRID0 Finset
open scoped BigOperators Classical

section Generic

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

lemma sum_mul_centered (w g : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) :
    ∑ ω, w ω * (g ω - ∑ η, w η * g η) ^ 2 = ∑ ω, w ω * g ω ^ 2 - (∑ ω, w ω * g ω) ^ 2 := by
  have h1 : ∀ ω, w ω * (g ω - ∑ η, w η * g η) ^ 2
      = w ω * g ω ^ 2 - 2 * (∑ η, w η * g η) * (w ω * g ω)
        + (∑ η, w η * g η) ^ 2 * w ω := by
    intro ω; ring
  rw [Finset.sum_congr rfl (fun ω _ => h1 ω), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hw1]
  ring

lemma quad_form_eq (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    dotProduct (star x) (Matrix.mulVec M x) = ∑ i, x i * ∑ j, M i j * x j := by
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

lemma sq_sum_le_card (x t : ι → ℝ) (ht : ∀ i, t i ^ 2 = 1) :
    (∑ i, x i * t i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ))
    (fun i => x i * t i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_pow, ht] at h
  simpa [Finset.sum_const, Finset.card_univ, mul_comm] using h

lemma abs_le_one_of_sq_eq_one (t : ℝ) (h : t ^ 2 = 1) : |t| ≤ 1 := by
  nlinarith [abs_nonneg t, sq_abs t]

lemma abs_wsum_le (w f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hf : ∀ ω, |f ω| ≤ 1) : |∑ ω, w ω * f ω| ≤ 1 := by
  have h1 : ∑ ω, |w ω * f ω| ≤ ∑ ω, w ω := by
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [abs_mul, abs_of_nonneg (hw0 ω)]
    exact mul_le_of_le_one_right (hw0 ω) (hf ω)
  have h2 := Finset.abs_sum_le_sum_abs (fun ω => w ω * f ω) Finset.univ
  linarith

lemma quad_expand (w : Ω → ℝ) (s : Ω → ι → ℝ) (x : ι → ℝ) (C : Matrix ι ι ℝ)
    (hC : ∀ i j, C i j = ∑ ω, w ω * (s ω i * s ω j) - (∑ ω, w ω * s ω i) * (∑ ω, w ω * s ω j)) :
    ∑ i, x i * ∑ j, C i j * x j
      = ∑ ω, w ω * (∑ i, x i * s ω i) ^ 2 - (∑ ω, w ω * ∑ i, x i * s ω i) ^ 2 := by
  have hA : ∑ ω, w ω * (∑ i, x i * s ω i) ^ 2
      = ∑ i, ∑ j, x i * x j * ∑ ω, w ω * (s ω i * s ω j) := by
    have step : ∀ ω, w ω * (∑ i, x i * s ω i) ^ 2
        = ∑ i, ∑ j, x i * x j * (w ω * (s ω i * s ω j)) := by
      intro ω
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun ω _ => step ω, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hB : ∑ ω, w ω * ∑ i, x i * s ω i = ∑ i, x i * ∑ ω, w ω * s ω i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hA, hB, sq, Finset.sum_mul_sum]
  have row : ∀ i, x i * ∑ j, C i j * x j
      = ∑ j, (x i * x j * ∑ ω, w ω * (s ω i * s ω j)
          - (x i * ∑ ω, w ω * s ω i) * (x j * ∑ ω, w ω * s ω j)) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hC]
    ring
  rw [Finset.sum_congr rfl fun i _ => row i]
  simp only [Finset.sum_sub_distrib]

lemma wcov_posSemidef (w : Ω → ℝ) (s : Ω → ι → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (C : Matrix ι ι ℝ)
    (hC : ∀ i j, C i j = ∑ ω, w ω * (s ω i * s ω j) - (∑ ω, w ω * s ω i) * (∑ ω, w ω * s ω j)) :
    C.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hC]
    congr 1
    · exact Finset.sum_congr rfl fun ω _ => by ring
    · exact mul_comm _ _
  · rw [quad_form_eq, quad_expand w s x C hC]
    have h := sum_mul_centered w (fun ω => ∑ i, x i * s ω i) hw1
    simp only at h
    rw [← h]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (sq_nonneg _)

lemma wcov_le_card (w : Ω → ℝ) (s : Ω → ι → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (hs : ∀ ω i, s ω i ^ 2 = 1) (C : Matrix ι ι ℝ)
    (hC : ∀ i j, C i j = ∑ ω, w ω * (s ω i * s ω j) - (∑ ω, w ω * s ω i) * (∑ ω, w ω * s ω j)) :
    ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) - C).PosSemidef := by
  have hsym : ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) - C).IsHermitian := by
    have hH := (wcov_posSemidef w s hw0 hw1 C hC).isHermitian
    ext i j
    have hij := congrFun (congrFun hH j) i
    simp only [Matrix.conjTranspose_apply, star_trivial] at hij
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, hij]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x => ?_⟩
  have hM : ∀ i, ∑ j, ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) - C) i j * x j
      = (Fintype.card ι : ℝ) * x i - ∑ j, C i j * x j := by
    intro i
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib]
  have hrow : ∑ i, x i * ∑ j, ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) - C) i j * x j
      = (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 - ∑ i, x i * ∑ j, C i j * x j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM i]
    ring
  rw [quad_form_eq, hrow, quad_expand w s x C hC]
  have hbound : ∑ ω, w ω * (∑ i, x i * s ω i) ^ 2
      ≤ (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
    calc ∑ ω, w ω * (∑ i, x i * s ω i) ^ 2
        ≤ ∑ ω, w ω * ((Fintype.card ι : ℝ) * ∑ i, x i ^ 2) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (sq_sum_le_card x (fun i => s ω i) (fun i => hs ω i))
              (hw0 ω)
      _ = (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
          rw [← Finset.sum_mul, hw1, one_mul]
  have hnn := sq_nonneg (∑ ω, w ω * ∑ i, x i * s ω i)
  linarith

omit [Fintype ι] in

lemma wcov_bounded (w : Ω → ℝ) (s : Ω → ι → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (hs : ∀ ω i, s ω i ^ 2 = 1) (C : Matrix ι ι ℝ)
    (hC : ∀ i j, C i j = ∑ ω, w ω * (s ω i * s ω j) - (∑ ω, w ω * s ω i) * (∑ ω, w ω * s ω j))
    (i j : ι) : |C i j| ≤ 2 := by
  have hs1 : ∀ ω i, |s ω i| ≤ 1 := fun ω i => abs_le_one_of_sq_eq_one _ (hs ω i)
  have hP : |∑ ω, w ω * (s ω i * s ω j)| ≤ 1 :=
    abs_wsum_le w _ hw0 hw1 (fun ω => by
      rw [abs_mul]
      nlinarith [abs_nonneg (s ω i), abs_nonneg (s ω j), hs1 ω i, hs1 ω j])
  have hI : |∑ ω, w ω * s ω i| ≤ 1 := abs_wsum_le w _ hw0 hw1 (fun ω => hs1 ω i)
  have hJ : |∑ ω, w ω * s ω j| ≤ 1 := abs_wsum_le w _ hw0 hw1 (fun ω => hs1 ω j)
  have hIJ : |(∑ ω, w ω * s ω i) * (∑ ω, w ω * s ω j)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (∑ ω, w ω * s ω i), abs_nonneg (∑ ω, w ω * s ω j)]
  rw [hC i j]
  have a1 := abs_le.mp hP
  have a2 := abs_le.mp hIJ
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma wcov_trace (w : Ω → ℝ) (s : Ω → ι → ℝ)
    (hw1 : ∑ ω, w ω = 1) (hs : ∀ ω i, s ω i ^ 2 = 1) (C : Matrix ι ι ℝ)
    (hC : ∀ i j, C i j = ∑ ω, w ω * (s ω i * s ω j) - (∑ ω, w ω * s ω i) * (∑ ω, w ω * s ω j)) :
    Matrix.trace C = (Fintype.card ι : ℝ) - ∑ i, (∑ ω, w ω * s ω i) ^ 2 := by
  have hdiag : ∀ i, ∑ ω, w ω * (s ω i * s ω i) = 1 := by
    intro i
    have h : ∀ ω, w ω * (s ω i * s ω i) = w ω := fun ω => by
      rw [← sq, hs ω i, mul_one]
    rw [Finset.sum_congr rfl fun ω _ => h ω, hw1]
  simp only [Matrix.trace, Matrix.diag_apply, hC, hdiag, sq, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Generic

theorem main : SpinGlass.BP.GC.SpinCovariance := by
  intro V _ p hF
  have hs : ∀ σ : Config V, ∀ i, spin σ i ^ 2 = 1 := by
    intro σ i
    unfold spin
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq i j
    show Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
      p.continuation bx.1 q bx.2 (fun σ ↦ spin σ i * spin σ j)
        - p.continuation bx.1 q bx.2 (fun σ ↦ spin σ i)
          * p.continuation bx.1 q bx.2 (fun σ ↦ spin σ j))
    exact (hF.measurable q hq _).sub ((hF.measurable q hq _).mul (hF.measurable q hq _))
  · intro q hq b x
    exact wcov_posSemidef (continuationWeight p b q x) (fun σ i => spin σ i)
      (hF.nonneg q hq b x) (hF.sum_one q hq b x) (p.covariance b q x)
      (fun i j => by simp only [Trial.covariance, hF.expectation q hq b x])
  · intro q hq b x
    exact wcov_le_card (continuationWeight p b q x) (fun σ i => spin σ i)
      (hF.nonneg q hq b x) (hF.sum_one q hq b x) hs (p.covariance b q x)
      (fun i j => by simp only [Trial.covariance, hF.expectation q hq b x])
  · intro q hq b x i j
    exact wcov_bounded (continuationWeight p b q x) (fun σ i => spin σ i)
      (hF.nonneg q hq b x) (hF.sum_one q hq b x) hs (p.covariance b q x)
      (fun i j => by simp only [Trial.covariance, hF.expectation q hq b x]) i j
  · intro q hq b x
    simp only [hF.expectation q hq b x]
    exact wcov_trace (continuationWeight p b q x) (fun σ i => spin σ i)
      (hF.sum_one q hq b x) hs (p.covariance b q x)
      (fun i j => by simp only [Trial.covariance, hF.expectation q hq b x])

end SpinGlass.W.GC020
