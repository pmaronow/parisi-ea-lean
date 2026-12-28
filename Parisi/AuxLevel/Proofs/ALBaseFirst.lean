module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open scoped ContDiff
open Parisi Parisi.Spatial

private theorem al_abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

private theorem al_nonempty_spin (d : Dim) (L : Side) : Nonempty (ALSpin d L) :=
  ⟨fun _ => true⟩

private theorem al_weight_pos {d : Dim} {L : Side} (H : ALTable d L) (x : Vec d L)
    (σ : ALSpin d L) : 0 < alTerminalWeight H x σ :=
  Real.exp_pos _

private theorem al_twist_line {d : Dim} {L : Side} (x : Vec d L) (i : Torus d L) (t : ℝ)
    (σ : ALSpin d L) :
    twist (fun _ => 1) (alLine x i t) σ = twist (fun _ => 1) x σ + t * sign (σ i) := by
  have hsum : ∑ j, t * (Pi.single i (1:ℝ) : Torus d L → ℝ) j * sign (σ j) = t * sign (σ i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  unfold twist alLine
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, add_mul, Finset.sum_add_distrib]
  rw [hsum]

private theorem al_backward_line {d : Dim} {L : Side} (H : ALTable d L) (x : Vec d L)
    (i : Torus d L) (t : ℝ) :
    backward H 1 0 (alLine x i t) =
      Real.log (∑ σ, Real.exp (H σ + twist (fun _ => 1) x σ + t * sign (σ i))) := by
  simp only [backward, partition, al_twist_line, add_assoc]

private theorem al_backward_hasDerivAt {d : Dim} {L : Side} (H : ALTable d L) (x : Vec d L)
    (i : Torus d L) :
    HasDerivAt (fun t => backward H 1 0 (alLine x i t)) (alTerminalMean H x i) 0 := by
  have := al_nonempty_spin d L
  have hpos : 0 < ∑ σ, Real.exp (H σ + twist (fun _ => 1) x σ) :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hf : HasDerivAt
      (fun t : ℝ => ∑ σ, Real.exp (H σ + twist (fun _ => 1) x σ + t * sign (σ i)))
      (∑ σ, Real.exp (H σ + twist (fun _ => 1) x σ) * sign (σ i)) 0 := by
    refine HasDerivAt.fun_sum (fun σ _ => ?_)
    have h1 : HasDerivAt (fun t : ℝ => H σ + twist (fun _ => 1) x σ + t * sign (σ i))
        (sign (σ i)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (sign (σ i))).const_add
        (H σ + twist (fun _ => 1) x σ)
    simpa using h1.exp
  have hne : (∑ σ, Real.exp (H σ + twist (fun _ => 1) x σ + (0:ℝ) * sign (σ i))) ≠ 0 := by
    simpa using hpos.ne'
  have hlog := hf.log hne
  have e : (fun t => backward H 1 0 (alLine x i t)) =
      fun t => Real.log (∑ σ, Real.exp (H σ + twist (fun _ => 1) x σ + t * sign (σ i))) :=
    funext (fun t => al_backward_line H x i t)
  rw [e]
  convert hlog using 1
  simp [alTerminalMean, alTerminalWeight]

private theorem al_alD_eq {d : Dim} {L : Side} (H : ALTable d L)
    (hc : ContDiff ℝ ∞ (backward H 1 0)) (i : Torus d L) (x : Vec d L) :
    alD (backward H 1 0) i x = alTerminalMean H x i := by
  have hd : DifferentiableAt ℝ (backward H 1 0) x := (hc.differentiable (by simp)) x
  have hx0 : alLine x i 0 = x := by simp [alLine]
  have hl : HasDerivAt (fun t : ℝ => alLine x i t) (Pi.single i (1:ℝ) : Torus d L → ℝ) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ) : Torus d L → ℝ)).const_add x
    simpa [alLine] using this
  have hF : HasFDerivAt (backward H 1 0) (fderiv ℝ (backward H 1 0) x) (alLine x i 0) := by
    rw [hx0]
    exact hd.hasFDerivAt
  have hcomp : HasDerivAt (backward H 1 0 ∘ fun t : ℝ => alLine x i t)
      (fderiv ℝ (backward H 1 0) x (Pi.single i (1:ℝ))) 0 :=
    HasFDerivAt.comp_hasDerivAt (0:ℝ) hF hl
  have h2 := al_backward_hasDerivAt H x i
  have huniq := hcomp.unique h2
  unfold alD
  exact huniq

private theorem al_terminal_abs_le {d : Dim} {L : Side} (H : ALTable d L) (x : Vec d L)
    (i : Torus d L) :
    |alTerminalMean H x i| ≤ 1 := by
  have := al_nonempty_spin d L
  have hpos : 0 < ∑ σ, alTerminalWeight H x σ :=
    Finset.sum_pos (fun σ _ => al_weight_pos H x σ) Finset.univ_nonempty
  unfold alTerminalMean
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  calc |∑ σ, alTerminalWeight H x σ * sign (σ i)|
      ≤ ∑ σ, |alTerminalWeight H x σ * sign (σ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ, alTerminalWeight H x σ := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [abs_mul, al_abs_sign, mul_one, abs_of_pos (al_weight_pos H x σ)]

public theorem ALBaseFirst : Parisi.ALBaseFirstStatement := by
  unfold Parisi.ALBaseFirstStatement
  intro d L H hc i x
  exact ⟨al_alD_eq H hc i x, al_terminal_abs_le H x i⟩

end Parisi.AuxLevel.Proofs
