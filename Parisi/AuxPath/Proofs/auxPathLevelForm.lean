module
public import Parisi.AuxPath.Statements.Levels

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath

private lemma sign_mul_self_eq_one (b : Bool) : Parisi.sign b * Parisi.sign b = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma sign_abs_le_one (b : Bool) : |Parisi.sign b| ≤ 1 := by
  cases b <;> simp [Parisi.sign]

private lemma site_abs_le {d : Dim} {L : Side} (i : Torus d L) (σ : Cube d L) :
    |site i σ| ≤ 1 :=
  sign_abs_le_one (σ i)

private lemma pair_self_eq_one {d : Dim} {L : Side} (i : Torus d L) (σ : Cube d L) :
    pair i i σ = 1 :=
  sign_mul_self_eq_one (σ i)

private lemma dOne_pair_self {d : Dim} {L : Side} {H : Cube d L → ℝ} {j : ℕ}
    {x : Parisi.Spatial.Vec d L} (hfl : firstLaw H j x) (i : Torus d L) :
    dOne H (pair i i) j x = 1 := by
  unfold firstLaw at hfl
  obtain ⟨w, -, hw1, hB⟩ := hfl
  rw [hB (pair i i)]
  have hsum : (∑ σ, w σ * pair i i σ) = ∑ σ, w σ :=
    Finset.sum_congr rfl (fun σ _ => by rw [pair_self_eq_one i σ, mul_one])
  rw [hsum]
  exact hw1

private lemma coeff_eq {d : Dim} (k : ℕ) (hk : k ≤ Parisi.Spatial.depth d) :
    Parisi.AuxPath.m d (Parisi.Spatial.depth d - k) =
      ((k : ℝ) + 1) / (Parisi.Spatial.levels d : ℝ) := by
  have hl : (Parisi.Spatial.levels d : ℝ) = (Parisi.Spatial.depth d : ℝ) + 1 := by
    simp only [Parisi.Spatial.levels, Nat.cast_add, Nat.cast_one]
  have hs : ((Parisi.Spatial.depth d - k : ℕ) : ℝ) = (Parisi.Spatial.depth d : ℝ) - k :=
    Nat.cast_sub hk
  unfold Parisi.AuxPath.m
  rw [hs, hl]
  congr 1
  ring

private lemma level_core {d : Dim} {L : Side}
    (hVar : Parisi.auxPathVarianceFormStatement) (hsf : scalarFacts d L)
    (H : Cube d L → ℝ) (j : ℕ) (hj : j ≤ Parisi.Spatial.depth d)
    (x : Parisi.Spatial.Vec d L)
    (G : Parisi.Spatial.Vec d L) (S Hs C : Parisi.Spatial.Mat d L) (c : ℝ)
    (hc : m d j = c)
    (hG : ∀ i, G i = dOne H (site i) j x)
    (hS : ∀ i l, S i l = dOne H (pair i l) j x)
    (hHs : ∀ v, Parisi.Spatial.ip v (Parisi.Spatial.act Hs v) = dTwo H (direction v) j x)
    (hC : ∀ i l, C i l = S i l - G i * G l) :
    (∀ i, |G i| ≤ 1) ∧
    (∀ v, 0 ≤ Parisi.Spatial.ip v (Parisi.Spatial.act C v) ∧
      c * Parisi.Spatial.ip v (Parisi.Spatial.act C v) ≤
        Parisi.Spatial.ip v (Parisi.Spatial.act Hs v)) ∧
    (∀ i, C i i ≤ 1) := by
  unfold scalarFacts at hsf
  obtain ⟨hctrl, -, hfl, -, -, hlast⟩ := hsf
  unfold Parisi.AuxPath.controls at hctrl
  have hfirst : firstLaw H j x := hfl H j hj x
  refine ⟨fun i => ?_, fun v => ?_, fun i => ?_⟩
  · rw [hG i]
    exact ((hctrl (site i) j hj).2.2 1 zero_le_one (fun σ => site_abs_le i σ) H x).1
  · have hCeq : ∀ i l, C i l = dOne H (pair i l) j x - dOne H (site i) j x * dOne H (site l) j x := by
      intro i l
      rw [hC i l, hS i l, hG i, hG l]
    have hMat : (fun i l => dOne H (pair i l) j x - dOne H (site i) j x * dOne H (site l) j x)
        = C := funext fun i => funext fun l => (hCeq i l).symm
    have hV := hVar d L H j x hfirst v
    have hV2 : varianceAt H (direction v) j x = Parisi.Spatial.ip v (Parisi.Spatial.act C v) :=
      hV.trans (congrArg (fun M => Parisi.Spatial.ip v (Parisi.Spatial.act M v)) hMat)
    have h1 := (hlast H (direction v) j hj x).1
    have h2 := (hlast H (direction v) j hj x).2
    rw [hV2] at h1 h2
    rw [← hHs v] at h2
    subst hc
    exact ⟨h1, h2⟩
  · rw [hC i i, hS i i, dOne_pair_self hfirst i]
    linarith [mul_self_nonneg (G i)]

public theorem auxPathLevelForm : Parisi.auxPathLevelFormStatement := by
  unfold Parisi.auxPathLevelFormStatement
  intro hVar p d L hsf hIDs k hk z
  unfold Parisi.AuxPath.levelIDs at hIDs
  obtain ⟨hG, hS, hHs⟩ := hIDs k hk z
  exact level_core hVar hsf
    (Parisi.profileEnergy p (Parisi.torusK d L) (Parisi.Spatial.noisePart z))
    (Parisi.Spatial.depth d - k) (Nat.sub_le _ _)
    (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k)
    (Parisi.Spatial.levelGradient p z k) (Parisi.Spatial.levelSpinPair p z k)
    (Parisi.Spatial.levelHessian p z k) (Parisi.Spatial.levelCov p z k)
    (((k : ℝ) + 1) / (Parisi.Spatial.levels d : ℝ))
    (coeff_eq k hk)
    (fun i => hG i) (fun i l => hS i l) hHs (fun i l => rfl)

end Parisi.AuxPath.Proofs
