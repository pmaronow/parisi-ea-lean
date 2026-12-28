module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial Parisi.AuxPath

variable {d : Dim} {L : Side}

private lemma spinLine_zero_eq (H B : Cube d L → ℝ) (x : Vec d L) :
    spinLine H B 0 x =
      fun t => Real.log (partition (fun σ => endEnergy H x σ + t * B σ)) := by
  funext t
  have hfun : (fun σ => (H σ + t * B σ) + twist (fun _ => 1) x σ) =
      fun σ => endEnergy H x σ + t * B σ := by
    funext σ
    simp only [endEnergy]
    ring
  show Real.log (partition (fun σ => (H σ + t * B σ) + twist (fun _ => 1) x σ)) =
    Real.log (partition (fun σ => endEnergy H x σ + t * B σ))
  rw [hfun]

private lemma spinJet_deriv (hJet : auxPathSpinJetStatement)
    (E B : Cube d L → ℝ) (b : ℝ) (hb : 0 ≤ b) (hB : ∀ σ, |B σ| ≤ b) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (partition (fun σ => E σ + s * B σ)))
      (spinAvg (fun σ => E σ + t * B σ) B) t ∧
    HasDerivAt (fun s : ℝ => spinAvg (fun σ => E σ + s * B σ) B)
      (spinAvg (fun σ => E σ + t * B σ) (fun σ => B σ ^ 2) -
        spinAvg (fun σ => E σ + t * B σ) B ^ 2) t := by
  have J : jet (fun s : ℝ => Real.log (partition (fun σ => E σ + s * B σ)))
      (fun s : ℝ => spinAvg (fun σ => E σ + s * B σ) B)
      (fun s : ℝ => spinAvg (fun σ => E σ + s * B σ) (fun σ => B σ ^ 2) -
        spinAvg (fun σ => E σ + s * B σ) B ^ 2) b (2 * b ^ 2) :=
    hJet d L E B b hb hB
  exact ⟨(J t).1, (J t).2.1⟩

private lemma abs_le_sum_abs (B : Cube d L → ℝ) (σ : Cube d L) :
    |B σ| ≤ ∑ τ, |B τ| :=
  Finset.single_le_sum (f := fun τ => |B τ|) (fun τ _ => abs_nonneg (B τ))
    (Finset.mem_univ σ)

private lemma exists_bound (B : Cube d L → ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ σ, |B σ| ≤ b :=
  ⟨∑ τ, |B τ|, Finset.sum_nonneg (fun τ _ => abs_nonneg (B τ)),
    fun σ => abs_le_sum_abs B σ⟩

private lemma sq_bound (B : Cube d L → ℝ) (b : ℝ) (hB : ∀ σ, |B σ| ≤ b) :
    ∀ σ, |sqTest B σ| ≤ b ^ 2 := by
  intro σ
  show |B σ ^ 2| ≤ b ^ 2
  rw [abs_of_nonneg (sq_nonneg (B σ))]
  have h := abs_le.mp (hB σ)
  nlinarith [h.1, h.2]

public theorem auxPathSpinTerminal : Parisi.auxPathSpinTerminalStatement := by
  intro hJet d L H B x
  obtain ⟨b, hb, hB⟩ := exists_bound B
  have hB2 := sq_bound B b hB

  have hF : deriv (fun s : ℝ => Real.log (partition (fun σ => endEnergy H x σ + s * B σ))) =
      fun s => spinAvg (fun σ => endEnergy H x σ + s * B σ) B :=
    funext fun s => (spinJet_deriv hJet (endEnergy H x) B b hb hB s).1.deriv
  have hD1 : dOne H B 0 x = spinAvg (endEnergy H x) B := by
    unfold dOne
    rw [spinLine_zero_eq, (spinJet_deriv hJet (endEnergy H x) B b hb hB 0).1.deriv]
    simp only [zero_mul, add_zero]
  have hD2 : dOne H (sqTest B) 0 x = spinAvg (endEnergy H x) (sqTest B) := by
    unfold dOne
    rw [spinLine_zero_eq,
      (spinJet_deriv hJet (endEnergy H x) (sqTest B) (b ^ 2) (sq_nonneg b) hB2 0).1.deriv]
    simp only [zero_mul, add_zero]

  have hD22 : dTwo H B 0 x =
      spinAvg (endEnergy H x) (fun σ => B σ ^ 2) - spinAvg (endEnergy H x) B ^ 2 := by
    unfold dTwo
    rw [spinLine_zero_eq, hF]
    have h := (spinJet_deriv hJet (endEnergy H x) B b hb hB 0).2.deriv
    simp only [zero_mul, add_zero] at h
    exact h
  unfold varianceAt
  rw [hD22, hD1, hD2]
  rfl

end Parisi.AuxPath.Proofs
