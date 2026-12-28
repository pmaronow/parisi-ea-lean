module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem sign_sq_one (s : Bool) : Parisi.sign s ^ 2 = 1 := by
  cases s <;> norm_num [Parisi.sign]

private theorem sizeSq_signedVec_eq {d : Dim} {L : Side}
    (σ : Parisi.Spin (Torus d L)) (g : Vec d L) :
    sizeSq (signedVec σ g) = sizeSq g := by
  unfold sizeSq signedVec
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_pow, sign_sq_one, one_mul]

private theorem sizeSq_le_alN {d : Dim} {L : Side} (g : Vec d L)
    (hg : ∀ x, |g x| ≤ 1) : sizeSq g ≤ alN d L := by
  unfold sizeSq
  have h : ∀ x, g x ^ 2 ≤ 1 := fun x => by
    nlinarith [abs_nonneg (g x), sq_abs (g x), hg x]
  calc ∑ x, g x ^ 2 ≤ ∑ _x : Torus d L, (1 : ℝ) := Finset.sum_le_sum fun x _ => h x
    _ = alN d L := by simp [alN]

public theorem ALPsiNorm : Parisi.ALPsiNormStatement := by
  intro p d L hp hS j hj z σ

  obtain ⟨-, -, -, -, -, ⟨-, -, hOp, -, -, -⟩, -⟩ := hS

  obtain ⟨-, hB, -⟩ := hp
  obtain ⟨-, hgr, -⟩ := hB j hj z
  have h1 : sizeSq (psiLevel p j z σ) ≤ sizeSq (signedVec σ (levelGradient p z j)) := by
    have h := hOp.2 (signedVec σ (levelGradient p z j))
    rw [one_pow, one_mul] at h
    exact h
  rw [sizeSq_signedVec_eq] at h1
  exact h1.trans (sizeSq_le_alN (levelGradient p z j) hgr)

end Parisi.AuxLevel.Proofs
