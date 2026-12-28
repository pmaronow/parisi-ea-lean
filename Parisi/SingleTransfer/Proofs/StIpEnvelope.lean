module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open Parisi

private lemma abs_sq_le_exp_half (t : ℝ) :
    |t| ≤ 16 * Real.exp (|t| / 2) ∧ t ^ 2 ≤ 16 * Real.exp (|t| / 2) := by
  have ha : 0 ≤ |t| / 4 := by positivity
  have h1 : |t| / 4 ≤ Real.exp (|t| / 4) := by
    linarith [Real.add_one_le_exp (|t| / 4)]
  have h2 : Real.exp (|t| / 2) = Real.exp (|t| / 4) * Real.exp (|t| / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : (|t| / 4) * (|t| / 4) ≤ Real.exp (|t| / 4) * Real.exp (|t| / 4) :=
    mul_le_mul h1 h1 ha (Real.exp_nonneg _)
  have h4 : t ^ 2 = 16 * ((|t| / 4) * (|t| / 4)) := by
    rw [show (16 : ℝ) * ((|t| / 4) * (|t| / 4)) = |t| ^ 2 by ring, sq_abs]
  have h5 : |t| / 2 ≤ Real.exp (|t| / 2) := by
    linarith [Real.add_one_le_exp (|t| / 2)]
  constructor
  · linarith [abs_nonneg t]
  · rw [h4]
    have key : (|t| / 4) * (|t| / 4) ≤ Real.exp (|t| / 2) := by
      rw [h2]
      exact h3
    linarith

private lemma exp_le_three_halves (h t u : ℝ) (hu : |u| ≤ 3 / 2) :
    Real.exp (h + u * t) ≤ Real.exp (h + 3 / 2 * |t|) := by
  apply Real.exp_le_exp.mpr
  have h1 : u * t ≤ |u| * |t| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |u| * |t| ≤ 3 / 2 * |t| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  linarith

private lemma exp_split_two (h t : ℝ) :
    Real.exp (h + 2 * |t|) = Real.exp (h + 3 / 2 * |t|) * Real.exp (|t| / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma exp_two_abs_le (h t : ℝ) :
    Real.exp (h + 2 * |t|) ≤ Real.exp (h + 2 * t) + Real.exp (h + (-2 : ℝ) * t) := by
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · have e1 : h + 2 * |t| = h + 2 * t := by rw [h1]
    rw [e1]
    have := Real.exp_pos (h + (-2 : ℝ) * t)
    linarith
  · have e1 : h + 2 * |t| = h + (-2 : ℝ) * t := by
      rw [h1]
      ring
    rw [e1]
    have := Real.exp_pos (h + 2 * t)
    linarith

private lemma pointwise_bound (h t u : ℝ) (hu : |u| ≤ 3 / 2) :
    Real.exp (h + u * t) ≤ 16 * (Real.exp (h + 2 * t) + Real.exp (h + (-2 : ℝ) * t)) ∧
    |t| * Real.exp (h + u * t) ≤ 16 * (Real.exp (h + 2 * t) + Real.exp (h + (-2 : ℝ) * t)) ∧
    t ^ 2 * Real.exp (h + u * t) ≤ 16 * (Real.exp (h + 2 * t) + Real.exp (h + (-2 : ℝ) * t)) := by
  have hw : Real.exp (h + u * t) ≤ Real.exp (h + 3 / 2 * |t|) := exp_le_three_halves h t u hu
  have ha0 : 0 ≤ Real.exp (h + 3 / 2 * |t|) := (Real.exp_pos _).le
  have he1 : 1 ≤ Real.exp (|t| / 2) := Real.one_le_exp (by positivity)
  have hA1 : Real.exp (h + 3 / 2 * |t|) ≤ Real.exp (h + 3 / 2 * |t|) * Real.exp (|t| / 2) :=
    le_mul_of_one_le_right ha0 he1
  have hS0 : Real.exp (h + 3 / 2 * |t|) * Real.exp (|t| / 2)
      ≤ Real.exp (h + 2 * t) + Real.exp (h + (-2 : ℝ) * t) := by
    rw [← exp_split_two h t]
    exact exp_two_abs_le h t
  have hpos1 : 0 ≤ Real.exp (h + 2 * t) := (Real.exp_pos _).le
  have hpos2 : 0 ≤ Real.exp (h + (-2 : ℝ) * t) := (Real.exp_pos _).le
  have hab := abs_sq_le_exp_half t
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · have h1 : |t| * Real.exp (h + u * t) ≤ |t| * Real.exp (h + 3 / 2 * |t|) :=
      mul_le_mul_of_nonneg_left hw (abs_nonneg t)
    have h2 : |t| * Real.exp (h + 3 / 2 * |t|)
        ≤ 16 * Real.exp (|t| / 2) * Real.exp (h + 3 / 2 * |t|) :=
      mul_le_mul_of_nonneg_right hab.1 ha0
    have h3 : 16 * Real.exp (|t| / 2) * Real.exp (h + 3 / 2 * |t|)
        = 16 * (Real.exp (h + 3 / 2 * |t|) * Real.exp (|t| / 2)) := by ring
    linarith
  · have h1 : t ^ 2 * Real.exp (h + u * t) ≤ t ^ 2 * Real.exp (h + 3 / 2 * |t|) :=
      mul_le_mul_of_nonneg_left hw (sq_nonneg t)
    have h2 : t ^ 2 * Real.exp (h + 3 / 2 * |t|)
        ≤ 16 * Real.exp (|t| / 2) * Real.exp (h + 3 / 2 * |t|) :=
      mul_le_mul_of_nonneg_right hab.2 ha0
    have h3 : 16 * Real.exp (|t| / 2) * Real.exp (h + 3 / 2 * |t|)
        = 16 * (Real.exp (h + 3 / 2 * |t|) * Real.exp (|t| / 2)) := by ring
    linarith

public theorem StIpEnvelope : Parisi.StIpEnvelopeStatement := by
  intro Ω _ ν H T hE
  unfold Parisi.ST.Ip.expEnds at hE
  obtain ⟨_, _, _, hint2, hintm2⟩ := hE
  unfold Parisi.ST.Ip.dominated
  refine ⟨fun x => 16 * (Parisi.ST.Ip.weight H T 2 x + Parisi.ST.Ip.weight H T (-2) x),
    (hint2.add hintm2).const_mul 16, ?_⟩
  intro u hu x
  dsimp only
  unfold Parisi.ST.Ip.weight
  exact pointwise_bound (H x) (T x) u hu

end Parisi.SingleTransfer.Proofs
