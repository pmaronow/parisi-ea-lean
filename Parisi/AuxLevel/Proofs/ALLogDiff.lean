module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial
open scoped ContDiff

private lemma pathLog_eq_sub_potential {d : Dim} {L : Side} (p : Parameters)
    (w : ALInput d L) (σ : ALSpin d L) :
    pathLog p 1 w σ = (∑ j, w j ^ 2) / 2 - potential p 1 σ w := by
  unfold potential
  ring

private lemma contDiff_pathLog_line {d : Dim} {L : Side} (p : Parameters)
    (hp : pathFacts p d L) (z : ALInput d L) (i : Fin (depth d)) (x : Torus d L)
    (σ : ALSpin d L) :
    ContDiff ℝ 1 (fun t : ℝ => pathLog p 1 (alAt z i x t) σ) := by
  have hpot : ContDiff ℝ 1 (potential p 1 σ) :=
    ((hp.1 1 ⟨zero_le_one, le_rfl⟩).2 σ).1.of_le (by simp)
  have hupd : ContDiff ℝ 1 (fun t : ℝ => Function.update z (alIndex i x) t) :=
    contDiff_update 1 z (alIndex i x)
  have hq : ContDiff ℝ 1 (fun w : ALInput d L => ∑ j, w j ^ 2) := by
    fun_prop
  have hsub : ContDiff ℝ 1
      (fun t : ℝ => potential p 1 σ (Function.update z (alIndex i x) t)) :=
    hpot.comp hupd
  have hquad : ContDiff ℝ 1
      (fun t : ℝ => (∑ j, Function.update z (alIndex i x) t j ^ 2) / 2) :=
    (hq.comp hupd).div_const 2
  have heq : (fun t : ℝ => pathLog p 1 (alAt z i x t) σ) =
      fun t : ℝ => (∑ j, Function.update z (alIndex i x) t j ^ 2) / 2 -
        potential p 1 σ (Function.update z (alIndex i x) t) := by
    funext t
    exact pathLog_eq_sub_potential p (alAt z i x t) σ
  rw [heq]
  exact hquad.sub hsub

private lemma twist_shift {d : Dim} {L : Side} (x0 : Torus d L) (v : Vec d L) (c : ℝ)
    (σ : ALSpin d L) :
    twist (fun _ => 1) (v + c • Pi.single x0 1) σ =
      twist (fun _ => 1) v σ + c * sign (σ x0) := by
  have h2 : ∑ y, (c • (Pi.single x0 (1 : ℝ) : Vec d L)) y * sign (σ y) =
      c * sign (σ x0) := by
    rw [Finset.sum_eq_single x0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ x0) h
  unfold twist
  simp only [one_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [h2]

private lemma pathLog_line {d : Dim} {L : Side} (p : Parameters) (hpos : alPosition d L)
    (z : ALInput d L) (i : Fin (depth d)) (x : Torus d L) (σ : ALSpin d L) (t : ℝ) :
    pathLog p 1 (alAt z i x t) σ =
      profileEnergy p (torusK d L) (noisePart z) σ +
        (twist (fun _ => 1) (pathAt (pathPart z) (depth d)) σ +
          Real.sqrt (delta d) * (t - z (alIndex i x)) * sign (σ x)) -
      (∑ k ∈ Finset.range (levels d),
        levelFun p (alAt z i x t) 1 k (pathAt (pathPart (alAt z i x t)) k)) / levels d := by
  have hle : i.val + 1 ≤ depth d := by
    have := i.isLt
    omega
  have hpt := hpos z i x (depth d) t
  simp only [pathLog, one_mul]
  rw [hpt.1, hpt.2, twist_shift]
  simp only [hle, ↓reduceIte]

public theorem ALLogDiff : Parisi.ALLogDiffStatement := by
  intro p d L hp hpos hval z i x σ
  have hle : i.val + 1 ≤ depth d := by
    have := i.isLt
    omega
  have hvd : ∀ k, k ≤ depth d → ∀ t : ℝ, HasDerivAt
      (fun u => levelFun p (alAt z i x u) 1 k (pathAt (pathPart (alAt z i x u)) k))
      (if i.val + 1 ≤ k then Real.sqrt (delta d) * levelGradient p (alAt z i x t) k x else 0) t :=
    fun k hk t => hval z i x k hk t
  have hsum : ∀ t : ℝ, HasDerivAt
      (fun u => ∑ k ∈ Finset.range (levels d),
        levelFun p (alAt z i x u) 1 k (pathAt (pathPart (alAt z i x u)) k))
      (∑ k ∈ Finset.range (levels d),
        if i.val + 1 ≤ k then Real.sqrt (delta d) * levelGradient p (alAt z i x t) k x else 0) t := by
    intro t
    apply HasDerivAt.fun_sum
    intro k hk
    have hk' : k ≤ depth d := by
      have := Finset.mem_range.mp hk
      unfold levels at this
      omega
    exact hvd k hk' t
  have hlin : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => twist (fun _ => 1) (pathAt (pathPart z) (depth d)) σ +
        Real.sqrt (delta d) * (u - z (alIndex i x)) * sign (σ x))
      (Real.sqrt (delta d) * sign (σ x)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Real.sqrt (delta d) * (u - z (alIndex i x)))
        (Real.sqrt (delta d) * 1) t :=
      ((hasDerivAt_id' t).sub_const (z (alIndex i x))).const_mul (Real.sqrt (delta d))
    exact ((h1.mul_const (sign (σ x))).const_add
      (twist (fun _ => 1) (pathAt (pathPart z) (depth d)) σ)).congr_deriv (by ring)
  refine ⟨contDiff_pathLog_line p hp z i x σ, fun t => ?_⟩
  have hfun : (fun u => alLog p σ (alAt z i x u)) = fun u =>
      profileEnergy p (torusK d L) (noisePart z) σ +
        (twist (fun _ => 1) (pathAt (pathPart z) (depth d)) σ +
          Real.sqrt (delta d) * (u - z (alIndex i x)) * sign (σ x)) -
      (∑ k ∈ Finset.range (levels d),
        levelFun p (alAt z i x u) 1 k (pathAt (pathPart (alAt z i x u)) k)) / levels d := by
    funext u
    exact pathLog_line p hpos z i x σ u
  rw [hfun]
  have key := ((hlin t).const_add (profileEnergy p (torusK d L) (noisePart z) σ)).sub
    ((hsum t).div_const (levels d : ℝ))
  refine key.congr_deriv ?_
  have hsumeq : (∑ k ∈ Finset.range (levels d),
      if i.val + 1 ≤ k then Real.sqrt (delta d) * levelGradient p (alAt z i x t) k x else 0) =
      Real.sqrt (delta d) * ∑ k ∈ Finset.range (levels d),
        if i.val + 1 ≤ k then levelGradient p (alAt z i x t) k x else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  unfold alScore
  simp only [hle, ↓reduceIte]
  rw [hsumeq]
  ring

end Parisi.AuxLevel.Proofs
