module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.AuxPath

theorem spinLine_measurable_aux (d : Dim) (L : Side) (hA : analytic d L)
    (H B : Cube d L → ℝ) (j : ℕ) (hj : j ≤ depth d) (x : Vec d L) (t : ℝ) :
    Measurable (fun y : Vec d L => spinLine H B j (advance 1 x y) t) := by
  have hc : Continuous (fun w : (Cube d L → ℝ) × Vec d L => backward w.1 1 j w.2) :=
    (hA.1 1 j hj).continuous
  have hadv : Continuous (fun y : Vec d L => advance 1 x y) :=
    continuous_pi fun a => by simp only [advance]; fun_prop
  have hpair : Continuous (fun y : Vec d L => ((fun σ : Cube d L => H σ + t * B σ), advance 1 x y)) :=
    Continuous.prodMk continuous_const hadv
  exact (hc.comp hpair).measurable

theorem sum_abs_nonneg_aux (d : Dim) (L : Side) (B : Cube d L → ℝ) :
    0 ≤ ∑ σ, |B σ| :=
  Finset.sum_nonneg fun σ _ => abs_nonneg (B σ)

theorem abs_le_sum_abs_aux (d : Dim) (L : Side) (B : Cube d L → ℝ) (σ : Cube d L) :
    |B σ| ≤ ∑ τ, |B τ| :=
  Finset.single_le_sum (fun τ _ => abs_nonneg (B τ)) (Finset.mem_univ σ)

theorem spin_jet_aux (d : Dim) (L : Side)
    (hW : auxPathWalkStatement) (hC : auxPathSpinCurveStatement)
    (hA : analytic d L) (H B : Cube d L → ℝ) (j : ℕ) (hj : j ≤ depth d) (x : Vec d L) :
    jet (spinLine H B j x) (deriv (spinLine H B j x)) (deriv (deriv (spinLine H B j x)))
      (∑ σ, |B σ|) (2 * ((j : ℝ) + 1) * (∑ σ, |B σ|) ^ 2) := by
  have hG := hW d L hA H 1 j hj
  have hE := hC hW d L hA H B j hj x
  have hBm : Measurable B := measurable_of_countable B
  have hall : allowed (fun _ : Hist d L j => B) (∑ σ, |B σ|) :=
    ⟨sum_abs_nonneg_aux d L B, hBm.comp measurable_snd,
      fun _ σ => abs_le_sum_abs_aux d L B σ⟩
  rw [hE]
  exact (hG x (fun _ => B) _ hall).2.1

public theorem auxPathSpinFamily : Parisi.auxPathSpinFamilyStatement := by
  intro hW hC hD hN hS d L hA H B j hj x f
  have hstep := hS hN d L hA H 1 j hj x
  have hF0 : (fun y : Vec d L => spinLine H B j (advance 1 x y) 0) = nextLog H 1 j x := by
    funext y
    simp [spinLine, nextLog]
  have hreg : regular (iid (Torus d L)) (m d (j+1))
      (fun y : Vec d L => spinLine H B j (advance 1 x y) 0) := by
    have h := hstep.2.2.1
    rw [← hF0] at h
    exact h
  have hjet : ∀ y : Vec d L,
      jet (spinLine H B j (advance 1 x y)) (deriv (spinLine H B j (advance 1 x y)))
        (deriv (deriv (spinLine H B j (advance 1 x y))))
        (∑ σ, |B σ|) (2 * ((j : ℝ) + 1) * (∑ σ, |B σ|) ^ 2) :=
    fun y => spin_jet_aux d L hW hC hA H B j hj.le (advance 1 x y)
  have hm : ∀ t : ℝ, Measurable (fun y : Vec d L => spinLine H B j (advance 1 x y) t) :=
    fun t => spinLine_measurable_aux d L hA H B j hj.le x t
  have hg : ∀ t : ℝ, Measurable (fun y : Vec d L => deriv (spinLine H B j (advance 1 x y)) t) :=
    hD (Vec d L) (fun y => spinLine H B j (advance 1 x y)) hm
      (fun y t => (hjet y t).1)
  have hh : ∀ t : ℝ,
      Measurable (fun y : Vec d L => deriv (deriv (spinLine H B j (advance 1 x y))) t) :=
    hD (Vec d L) (fun y => deriv (spinLine H B j (advance 1 x y))) hg
      (fun y t => (hjet y t).2.1)
  refine ⟨∑ σ, |B σ|, 2 * ((j : ℝ) + 1) * (∑ σ, |B σ|) ^ 2, ?_⟩
  unfold family
  exact ⟨hstep.1, hstep.2.1, sum_abs_nonneg_aux d L B,
    mul_nonneg (by positivity) (sq_nonneg _), hreg,
    fun t => ⟨hm t, hg t, hh t⟩, fun y => hjet y⟩

end Parisi.AuxPath.Proofs
