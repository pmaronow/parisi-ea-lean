module
public import Parisi.AuxPath.Statements.Moments
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open MeasureTheory
open scoped ContDiff

namespace Parisi.AuxPath.Proofs

variable {d : Parisi.Dim} {L : Parisi.Side}

private lemma spinLine_contDiff
    (hA : Parisi.AuxPath.analytic d L) (H B : Parisi.AuxPath.Cube d L → ℝ)
    (j : ℕ) (hj : j ≤ Parisi.Spatial.depth d) (x : Parisi.Spatial.Vec d L) :
    ContDiff ℝ ∞ (fun t : ℝ => Parisi.AuxPath.spinLine H B j x t) := by
  have h1 := hA.1 1 j hj
  have h2 : ContDiff ℝ ∞ (fun t : ℝ =>
      ((fun σ => H σ + t * B σ, x) :
        (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L)) := by
    fun_prop
  exact h1.comp h2

private lemma spinLine_continuous
    (hA : Parisi.AuxPath.analytic d L) (B : Parisi.AuxPath.Cube d L → ℝ)
    (j : ℕ) (hj : j ≤ Parisi.Spatial.depth d) (t : ℝ) :
    Continuous (fun w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L =>
      Parisi.AuxPath.spinLine w.1 B j w.2 t) := by
  have h1 := (hA.1 1 j hj).continuous
  have h2 : Continuous (fun w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L =>
      ((fun σ => w.1 σ + t * B σ, w.2) :
        (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L)) := by
    fun_prop
  exact h1.comp h2

private lemma spinLine_measurable
    (hA : Parisi.AuxPath.analytic d L) (hD : Parisi.auxPathDerivMeasStatement)
    (B : Parisi.AuxPath.Cube d L → ℝ) (j : ℕ) (hj : j ≤ Parisi.Spatial.depth d) :
    Measurable (fun w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L =>
      Parisi.AuxPath.dOne w.1 B j w.2) ∧
    Measurable (fun w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L =>
      Parisi.AuxPath.dTwo w.1 B j w.2) := by
  have hm : ∀ t : ℝ, Measurable (fun w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L =>
      Parisi.AuxPath.spinLine w.1 B j w.2 t) :=
    fun t => (spinLine_continuous hA B j hj t).measurable
  have hd1 : ∀ (w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L) (t : ℝ),
      HasDerivAt (fun s => Parisi.AuxPath.spinLine w.1 B j w.2 s)
        (deriv (fun s => Parisi.AuxPath.spinLine w.1 B j w.2 s) t) t := by
    intro w t
    exact ((spinLine_contDiff hA w.1 B j hj w.2).differentiable (by simp)
      t).hasDerivAt
  have hfirst := hD ((Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L)
    (fun w t => Parisi.AuxPath.spinLine w.1 B j w.2 t) hm hd1
  have hdd : ∀ (w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L) (t : ℝ),
      HasDerivAt (fun s => deriv (fun u => Parisi.AuxPath.spinLine w.1 B j w.2 u) s)
        (deriv (fun s => deriv (fun u => Parisi.AuxPath.spinLine w.1 B j w.2 u) s) t) t := by
    intro w t
    have hc := (contDiff_infty_iff_deriv.mp (spinLine_contDiff hA w.1 B j hj w.2)).2
    exact ((hc.differentiable (by simp)) t).hasDerivAt
  have hsecond := hD ((Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L)
    (fun w t => deriv (fun u => Parisi.AuxPath.spinLine w.1 B j w.2 u) t)
    (fun t => hfirst t) hdd
  exact ⟨hfirst 0, hsecond 0⟩

private lemma spinLine_bounds
    (hW : Parisi.auxPathWalkStatement) (hC : Parisi.auxPathSpinCurveStatement)
    (hA : Parisi.AuxPath.analytic d L) (H B : Parisi.AuxPath.Cube d L → ℝ)
    (j : ℕ) (hj : j ≤ Parisi.Spatial.depth d) (x : Parisi.Spatial.Vec d L)
    (b : ℝ) (hb : 0 ≤ b) (hBb : ∀ σ, |B σ| ≤ b) :
    |Parisi.AuxPath.dOne H B j x| ≤ b ∧
      |Parisi.AuxPath.dTwo H B j x| ≤ 2 * ((j : ℝ) + 1) * b ^ 2 := by
  have hmeas : Measurable B := measurable_of_countable B
  have hallowed : Parisi.AuxPath.allowed (fun _ : Parisi.AuxPath.Hist d L j => B) b := by
    unfold Parisi.AuxPath.allowed
    exact ⟨hb, hmeas.comp measurable_snd, fun _ σ => hBb σ⟩
  have hG := hW d L hA H 1 j hj x (fun _ => B) b hallowed
  have h0 := hG.2.1 0
  have h1 : |deriv (Parisi.AuxPath.curve H 1 x (fun _ => B)) 0| ≤ b := h0.2.2.1
  have h2 : |deriv (deriv (Parisi.AuxPath.curve H 1 x (fun _ => B))) 0|
      ≤ 2 * ((j : ℝ) + 1) * b ^ 2 := h0.2.2.2
  have hspin : Parisi.AuxPath.spinLine H B j x =
      Parisi.AuxPath.curve H 1 x (fun _ => B) := hC hW d L hA H B j hj x
  constructor
  · show |deriv (Parisi.AuxPath.spinLine H B j x) 0| ≤ b
    rw [hspin]
    exact h1
  · show |deriv (deriv (Parisi.AuxPath.spinLine H B j x)) 0| ≤ 2 * ((j : ℝ) + 1) * b ^ 2
    rw [hspin]
    exact h2

public theorem auxPathSpinControl : Parisi.auxPathSpinControlStatement := by
  unfold Parisi.auxPathSpinControlStatement
  intro hW hC hD d L hA
  unfold Parisi.AuxPath.controls
  intro B j hj
  obtain ⟨hm1, hm2⟩ := spinLine_measurable hA hD B j hj
  refine ⟨hm1, hm2, ?_⟩
  intro b hb hBb H x
  exact spinLine_bounds hW hC hA H B j hj x b hb hBb

end Parisi.AuxPath.Proofs
