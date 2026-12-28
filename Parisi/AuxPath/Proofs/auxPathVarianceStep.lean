module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma measurable_advance_one (x : Vec d L) :
    Measurable (fun y : Vec d L => advance 1 x y) := by
  unfold advance
  fun_prop

private lemma m_succ_le (j : ℕ) : m d (j+1) ≤ m d j := by
  unfold m
  have hL : (0:ℝ) ≤ (levels d : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (by push_cast; linarith) hL

private lemma abs_affine_bound (T D a P b : ℝ) (hT : |T| ≤ P) (hD : |D| ≤ b) :
    |T + a * D ^ 2| ≤ P + |a| * b ^ 2 := by
  have hD2 : D ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs D, abs_nonneg D]
  have h1 : |a * D ^ 2| ≤ |a| * b ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
    exact mul_le_mul_of_nonneg_left hD2 (abs_nonneg a)
  exact (abs_add_le _ _).trans (add_le_add hT h1)

public theorem auxPathVarianceStep : Parisi.auxPathVarianceStepStatement := by
  intro hN hS hT hMono d L hA hctl H B j hj hvar x hU hUs
  have hM := hMono hN hS hT
  have hj' : j ≤ depth d := hj.le
  have hadv : Measurable (fun y : Vec d L => advance 1 x y) := measurable_advance_one x

  have hmF : Measurable (fun y : Vec d L => dOne H (sqTest B) j (advance 1 x y)) :=
    (hctl (sqTest B) j hj').1.comp ((measurable_const : Measurable fun _ : Vec d L => H).prodMk hadv)
  have hmD : Measurable (fun y : Vec d L => dOne H B j (advance 1 x y)) :=
    (hctl B j hj').1.comp ((measurable_const : Measurable fun _ : Vec d L => H).prodMk hadv)
  have hmT : Measurable (fun y : Vec d L => dTwo H B j (advance 1 x y)) :=
    (hctl B j hj').2.1.comp ((measurable_const : Measurable fun _ : Vec d L => H).prodMk hadv)
  have hmG : Measurable (fun y : Vec d L =>
      dTwo H B j (advance 1 x y) + m d (j+1) * dOne H B j (advance 1 x y) ^ 2) :=
    hmT.add (measurable_const.mul (hmD.pow_const 2))

  obtain ⟨b, hb0, hBb⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ σ, |B σ| ≤ b :=
    ⟨∑ σ, |B σ|, Finset.sum_nonneg (fun σ _ => abs_nonneg (B σ)),
      fun σ => Finset.single_le_sum (fun τ _ => abs_nonneg (B τ)) (Finset.mem_univ σ)⟩
  have hsq : ∀ σ, |sqTest B σ| ≤ b ^ 2 := by
    intro σ
    have h0 := abs_nonneg (B σ)
    have h2 := hBb σ
    show |B σ ^ 2| ≤ b ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (B σ)]
  have hbF : ∀ p, |dOne H (sqTest B) j p| ≤ b ^ 2 :=
    fun p => ((hctl (sqTest B) j hj').2.2 (b ^ 2) (sq_nonneg b) hsq H p).1
  have hbD : ∀ p, |dOne H B j p| ≤ b :=
    fun p => ((hctl B j hj').2.2 b hb0 hBb H p).1
  have hbT : ∀ p, |dTwo H B j p| ≤ 2 * ((j:ℝ) + 1) * b ^ 2 :=
    fun p => ((hctl B j hj').2.2 b hb0 hBb H p).2

  have hbound : ∃ C : ℝ, ∀ y : Vec d L,
      |dOne H (sqTest B) j (advance 1 x y)| ≤ C ∧
      |dTwo H B j (advance 1 x y) + m d (j+1) * dOne H B j (advance 1 x y) ^ 2| ≤ C := by
    refine ⟨b ^ 2 + (2 * ((j:ℝ) + 1) * b ^ 2 + |m d (j+1)| * b ^ 2), fun y => ⟨?_, ?_⟩⟩
    · have h1 : 0 ≤ 2 * ((j:ℝ) + 1) * b ^ 2 := by positivity
      have h2 : 0 ≤ |m d (j+1)| * b ^ 2 := by positivity
      linarith [hbF (advance 1 x y)]
    · have h := abs_affine_bound (dTwo H B j (advance 1 x y)) (dOne H B j (advance 1 x y))
        (m d (j+1)) (2 * ((j:ℝ) + 1) * b ^ 2) b (hbT (advance 1 x y)) (hbD (advance 1 x y))
      have h1 : 0 ≤ b ^ 2 := sq_nonneg b
      linarith

  have hpt : ∀ y : Vec d L,
      m d (j+1) * dOne H (sqTest B) j (advance 1 x y) ≤
        dTwo H B j (advance 1 x y) + m d (j+1) * dOne H B j (advance 1 x y) ^ 2 := by
    intro y
    obtain ⟨hv0, hv1⟩ := hvar (advance 1 x y)
    have hF : dOne H (sqTest B) j (advance 1 x y) =
        varianceAt H B j (advance 1 x y) + dOne H B j (advance 1 x y) ^ 2 := by
      unfold varianceAt
      ring
    have h3 : m d (j+1) * varianceAt H B j (advance 1 x y) ≤
        m d j * varianceAt H B j (advance 1 x y) :=
      mul_le_mul_of_nonneg_right (m_succ_le j) hv0
    rw [hF, mul_add]
    linarith

  have key := hM d L hA H j hj x (m d (j+1))
    (fun y => dOne H (sqTest B) j (advance 1 x y))
    (fun y => dTwo H B j (advance 1 x y) + m d (j+1) * dOne H B j (advance 1 x y) ^ 2)
    hmF hmG hbound hpt

  obtain ⟨hS1, _⟩ := hUs
  obtain ⟨_, hU2⟩ := hU
  show m d (j+1) * (dOne H (sqTest B) (j+1) x - dOne H B (j+1) x ^ 2) ≤ dTwo H B (j+1) x
  rw [hS1, mul_sub]
  linarith

end Parisi.AuxPath.Proofs
