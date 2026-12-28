module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial
open Parisi.AuxPath

private lemma allowed_of_prefix {d : Dim} {L : Side} {j : ℕ}
    (A : Hist d L j → ℝ) (b : ℝ) (hA : Measurable A) (hb : 0 ≤ b)
    (hAb : ∀ w, |A w| ≤ b) : allowed (fun w (_ : Cube d L) => A w) b :=
  ⟨hb, hA.comp measurable_fst, fun w _ => hAb w⟩

private lemma sq_abs_le_one {x : ℝ} (h : |x| ≤ 1) : |x ^ 2| ≤ 1 := by
  have h' := abs_le.mp h
  rw [abs_of_nonneg (sq_nonneg x)]
  nlinarith [h'.1, h'.2]

private lemma mul_abs_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x * y| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y]

private lemma energy_core {d : Dim} {L : Side} (H : Cube d L → ℝ) (hH : rootLinear H)
    (M0 M1 : Hist d L (depth d) → ℝ) (hM0 : Measurable M0) (hM1 : Measurable M1)
    (b0 : ∀ w, |M0 w| ≤ 1) (b1 : ∀ w, |M1 w| ≤ 1)
    (hcross : initial H (fun w _ => M0 w * M1 w) = initial H (fun w _ => M0 w ^ 2)) :
    initial H (fun w _ => (M1 w - M0 w) ^ 2) =
      initial H (fun w _ => M1 w ^ 2) - initial H (fun w _ => M0 w ^ 2) := by
  obtain ⟨-, hlin, -⟩ := hH
  have hF1 : allowed (fun w (_ : Cube d L) => M1 w ^ 2) 1 :=
    allowed_of_prefix _ 1 (hM1.pow_const 2) zero_le_one (fun w => sq_abs_le_one (b1 w))
  have hF0 : allowed (fun w (_ : Cube d L) => M0 w ^ 2) 1 :=
    allowed_of_prefix _ 1 (hM0.pow_const 2) zero_le_one (fun w => sq_abs_le_one (b0 w))
  have hP : allowed (fun w (_ : Cube d L) => M0 w * M1 w) 1 :=
    allowed_of_prefix _ 1 (hM0.mul hM1) zero_le_one (fun w => mul_abs_le_one (b0 w) (b1 w))
  have hsum : allowed (fun w (_ : Cube d L) => M1 w ^ 2 + 1 * M0 w ^ 2) 2 :=
    allowed_of_prefix _ 2 ((hM1.pow_const 2).add ((hM0.pow_const 2).const_mul 1)) (by norm_num)
      (fun w => by
        have h1 := abs_le.mp (sq_abs_le_one (b1 w))
        have h0 := abs_le.mp (sq_abs_le_one (b0 w))
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h0.1, h0.2])
  have e1 : initial H (fun w _ => M1 w ^ 2 + 1 * M0 w ^ 2) =
      initial H (fun w _ => M1 w ^ 2) + 1 * initial H (fun w _ => M0 w ^ 2) :=
    hlin (fun w _ => M1 w ^ 2) (fun w _ => M0 w ^ 2) 1 1 1 hF1 hF0
  have e2 : initial H (fun w _ => (M1 w ^ 2 + 1 * M0 w ^ 2) + (-2) * (M0 w * M1 w)) =
      initial H (fun w _ => M1 w ^ 2 + 1 * M0 w ^ 2) +
        (-2) * initial H (fun w _ => M0 w * M1 w) :=
    hlin (fun w _ => M1 w ^ 2 + 1 * M0 w ^ 2) (fun w _ => M0 w * M1 w) (-2) 2 1 hsum hP
  have e0 : initial H (fun w _ => (M1 w - M0 w) ^ 2) =
      initial H (fun w _ => (M1 w ^ 2 + 1 * M0 w ^ 2) + (-2) * (M0 w * M1 w)) :=
    congrArg (initial H) (funext fun w => funext fun σ => by ring)
  rw [e0, e2, e1, hcross]
  ring

public theorem auxPathEnergyStep : Parisi.auxPathEnergyStepStatement := by
  intro d L H B hH hR hP k hk
  have hR0 := hR k hk.le
  have hR1 := hR (k + 1) (Nat.succ_le_of_lt hk)
  obtain ⟨⟨hm0, -, -⟩, hb0, -, -⟩ := hR0
  obtain ⟨⟨hm1, -, -⟩, hb1, -, -⟩ := hR1
  obtain ⟨-, hcross⟩ := hP
  unfold jumpSq prefixSquare
  exact energy_core H hH (prefixMean H B k) (prefixMean H B (k + 1)) hm0 hm1 hb0 hb1
    (hcross k hk)

end Parisi.AuxPath.Proofs
