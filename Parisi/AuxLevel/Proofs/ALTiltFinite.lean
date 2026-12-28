module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open MeasureTheory
open Parisi.Spatial

private lemma alW_nonneg_aux {d : Dim} {L : Side} (a : ℝ) (f : Vec d L → ℝ)
    (x y : Vec d L) : 0 ≤ alW a f x y := by
  unfold alW
  exact (Real.exp_pos _).le

private lemma alW_continuous_aux {d : Dim} {L : Side} (a : ℝ) (f : Vec d L → ℝ)
    (hf : Continuous f) (x : Vec d L) : Continuous (alW a f x) := by
  have hs : Continuous (fun y : Vec d L => alStep x y) := by
    unfold alStep
    exact continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))
  unfold alW
  exact Real.continuous_exp.comp (continuous_const.mul (hf.comp hs))

private lemma alW_integrable_aux {d : Dim} {L : Side} (a : ℝ) (f : Vec d L → ℝ)
    (hf : Continuous f) (x : Vec d L) (B : Vec d L → ℝ)
    (hB : Integrable B (iid (Torus d L)).toMeasure)
    (hbd : ∀ y, alW a f x y ≤ B y) :
    Integrable (alW a f x) (iid (Torus d L)).toMeasure := by
  refine Integrable.mono' hB (alW_continuous_aux a f hf x).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_of_nonneg (alW_nonneg_aux a f x y)]
  exact hbd y

private lemma alZ_pos_aux {d : Dim} {L : Side} (a : ℝ) (f : Vec d L → ℝ) (x : Vec d L)
    (hi : Integrable (alW a f x) (iid (Torus d L)).toMeasure) :
    0 < alZ a f x := by
  have : NeZero (iid (Torus d L)).toMeasure := ⟨IsProbabilityMeasure.ne_zero _⟩
  unfold alZ
  exact integral_exp_pos (f := fun y => a * f (alStep x y)) hi

public theorem ALTiltFinite : Parisi.ALTiltFiniteStatement := by
  intro d L a f hf hdom x
  obtain ⟨B, hB, hbd⟩ := hdom x
  have hx : ∀ y, alW a f x y ≤ B y := fun y => hbd x (by simp) y
  have hint := alW_integrable_aux a f hf x B hB hx
  exact ⟨hint, alZ_pos_aux a f x hint⟩

end Parisi.AuxLevel.Proofs
