module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem sign_sq_one (s : Bool) : Parisi.sign s ^ 2 = 1 := by
  cases s <;> simp [Parisi.sign]

private theorem sizeSq_signedVec {d : Dim} {L : Side} (σ : Parisi.Spin (Torus d L))
    (v : Vec d L) : sizeSq (signedVec σ v) = sizeSq v := by
  unfold sizeSq signedVec
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_pow, sign_sq_one, one_mul]

private theorem sizeSq_sub_eq {d : Dim} {L : Side} (a b : Vec d L) :
    sizeSq (a - b) = sizeSq a + sizeSq b - 2 * ip a b := by
  unfold sizeSq ip
  have h : ∀ x, (a - b) x ^ 2 = (a x ^ 2 + b x ^ 2) - 2 * (a x * b x) := fun x => by
    simp only [Pi.sub_apply]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem sizeSq_sub_comm {d : Dim} {L : Side} (a b : Vec d L) :
    sizeSq (a - b) = sizeSq (b - a) := by
  unfold sizeSq
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem act_sub' {d : Dim} {L : Side} (M : Mat d L) (v w : Vec d L) :
    act M (v - w) = act M v - act M w := by
  funext x
  simp only [act, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem signedVec_sub {d : Dim} {L : Side} (σ : Parisi.Spin (Torus d L))
    (v w : Vec d L) : signedVec σ (v - w) = signedVec σ v - signedVec σ w := by
  funext x
  simp only [signedVec, Pi.sub_apply, mul_sub]

private theorem projected_sq_le {d : Dim} {L : Side} (M : Mat d L) (hM : OpBound M 1)
    (σ : Parisi.Spin (Torus d L)) (v : Vec d L) :
    sizeSq (act M (signedVec σ v)) ≤ sizeSq v := by
  have h := hM.2 (signedVec σ v)
  rw [one_pow, one_mul, sizeSq_signedVec] at h
  exact h

public theorem ALEdgePoint : Parisi.ALEdgePointStatement := by
  unfold Parisi.ALEdgePointStatement
  intro p d L hSF j z σ
  have hD : OpBound (centered d L) 1 := by
    unfold SpectrumFacts at hSF
    exact hSF.2.2.2.2.2.1.2.2.1
  have hdiff : psiLevel p j z σ - psiLevel p (j+1) z σ =
      act (centered d L) (signedVec σ (levelGradient p z j - levelGradient p z (j+1))) := by
    unfold psiLevel
    rw [signedVec_sub, act_sub']
  have hbound : sizeSq (psiLevel p j z σ - psiLevel p (j+1) z σ) ≤
      sizeSq (levelGradient p z (j+1) - levelGradient p z j) := by
    rw [hdiff]
    exact (projected_sq_le _ hD σ _).trans
      (le_of_eq (sizeSq_sub_comm (levelGradient p z j) (levelGradient p z (j+1))))
  have hexp := sizeSq_sub_eq (psiLevel p j z σ) (psiLevel p (j+1) z σ)
  show 1 * sizeSq (psiLevel p j z σ) + 1 * sizeSq (psiLevel p (j+1) z σ) +
      (-2) * ip (psiLevel p j z σ) (psiLevel p (j+1) z σ) ≤
      sizeSq (levelGradient p z (j+1) - levelGradient p z j)
  linarith

end Parisi.AuxLevel.Proofs
