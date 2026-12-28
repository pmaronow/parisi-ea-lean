module
public import Parisi.AuxPath.Statements.Tower

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.AuxPath

variable {d : Dim} {L : Side}

private theorem tilt_mul_left_aux {A : Type} [MeasurableSpace A] (μ : Law A) (mm c : ℝ)
    (f G : A → ℝ) : tilt μ mm f (fun y => c * G y) = c * tilt μ mm f G := by
  unfold tilt
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

private theorem tilt_one_aux {A : Type} [MeasurableSpace A] (μ : Law A) (mm : ℝ)
    (f : A → ℝ) (hm : mm ≠ 0)
    (hint : Integrable (fun y => Real.exp (mm * f y)) μ.toMeasure) :
    tilt μ mm f (fun _ => 1) = 1 := by
  have hpos : 0 < ∫ y, Real.exp (mm * f y) ∂μ.toMeasure := by
    rw [integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le) hint]
    have hsupp : Function.support (fun y => Real.exp (mm * f y)) = Set.univ := by
      ext y
      simp
    rw [hsupp, measure_univ]
    exact one_pos
  have hlog : ∀ y, Real.exp (mm * (f y - logMean μ mm f)) * 1
      = Real.exp (mm * f y) / ∫ y, Real.exp (mm * f y) ∂μ.toMeasure := by
    intro y
    have hl : mm * (Real.log (∫ y, Real.exp (mm * f y) ∂μ.toMeasure) / mm)
        = Real.log (∫ y, Real.exp (mm * f y) ∂μ.toMeasure) := by
      field_simp
    have h1 : mm * (f y - logMean μ mm f)
        = mm * f y - Real.log (∫ y, Real.exp (mm * f y) ∂μ.toMeasure) := by
      unfold logMean mass
      rw [mul_sub, hl]
    rw [mul_one, h1, Real.exp_sub, Real.exp_log hpos]
  calc tilt μ mm f (fun _ => 1)
      = ∫ y, Real.exp (mm * f y) / (∫ y, Real.exp (mm * f y) ∂μ.toMeasure) ∂μ.toMeasure := by
        unfold tilt
        congr 1
        funext y
        exact hlog y
    _ = (∫ y, Real.exp (mm * f y) ∂μ.toMeasure) / (∫ y, Real.exp (mm * f y) ∂μ.toMeasure) :=
        integral_div _ (fun y => Real.exp (mm * f y))
    _ = 1 := div_self hpos.ne'

private theorem spin_avg_scale_aux (H : Cube d L → ℝ) (x : Vec d L) (a : ℝ)
    (B : Cube d L → ℝ) :
    spinAvg (endEnergy H x) (fun _ => a) = a ∧
      spinAvg (endEnergy H x) (fun σ => a * B σ) = a * spinAvg (endEnergy H x) B := by
  have : Nonempty (Spin (Torus d L)) := ⟨fun _ => true⟩
  have hZ : 0 < partition (endEnergy H x) := by
    unfold partition
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  constructor
  · show (∑ σ, Real.exp (endEnergy H x σ) * a) / partition (endEnergy H x) = a
    have hs : ∑ σ, Real.exp (endEnergy H x σ) * a = partition (endEnergy H x) * a := by
      rw [partition, Finset.sum_mul]
    rw [hs]
    exact mul_div_cancel_left₀ a hZ.ne'
  · show (∑ σ, Real.exp (endEnergy H x σ) * (a * B σ)) / partition (endEnergy H x)
        = a * ((∑ σ, Real.exp (endEnergy H x σ) * B σ) / partition (endEnergy H x))
    have hs : ∑ σ, Real.exp (endEnergy H x σ) * (a * B σ)
        = a * ∑ σ, Real.exp (endEnergy H x σ) * B σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun σ _ => by ring)
    rw [hs]
    ring

private theorem walk_scale_aux (hA : analytic d L)
    (H : Cube d L → ℝ) : ∀ j : ℕ, j ≤ depth d → ∀ (x : Vec d L) (a : ℝ) (B : Cube d L → ℝ),
      walk H 1 j x (fun _ _ => a) = a ∧
        walk H 1 j x (fun _ σ => a * B σ) = a * walk H 1 j x (fun _ => B) := by
  intro j
  induction j with
  | zero =>
    intro _ x a B
    exact spin_avg_scale_aux H x a B
  | succ j ih =>
    intro hj x a B
    have hjd : j < depth d := by omega
    have hj' : j ≤ depth d := by omega
    have hm : (0 : ℝ) < m d (j+1) := by
      have hlev : ((levels d : ℕ) : ℝ) = (depth d : ℝ) + 1 := by
        unfold levels
        push_cast
        ring
      have hjle : ((j+1 : ℕ) : ℝ) ≤ (depth d : ℝ) := by exact_mod_cast hj
      unfold m
      apply div_pos
      · rw [hlev]
        push_cast at hjle ⊢
        linarith
      · rw [hlev]
        positivity
    have hint : Integrable (fun y => Real.exp (m d (j+1) * nextLog H 1 j x y))
        (iid (Torus d L)).toMeasure := hA.2 1 j hjd H x
    have hone := tilt_one_aux (iid (Torus d L)) (m d (j+1)) (nextLog H 1 j x) hm.ne' hint
    have hw : ∀ F : Pay d L (j+1), walk H 1 (j+1) x F
        = tilt (iid (Torus d L)) (m d (j+1)) (nextLog H 1 j x)
            (fun y => walk H 1 j (advance 1 x y) (tailPay F y)) := fun F => rfl
    constructor
    · have hc : tilt (iid (Torus d L)) (m d (j+1)) (nextLog H 1 j x) (fun _ => a) = a := by
        have h := tilt_mul_left_aux (iid (Torus d L)) (m d (j+1)) a (nextLog H 1 j x)
          (fun _ => 1)
        simp only [mul_one] at h
        rw [h, hone, mul_one]
      have hfun : (fun y => walk H 1 j (advance 1 x y) (tailPay (fun _ _ => a) y))
          = fun _ => a := by
        funext y
        exact (ih hj' (advance 1 x y) a B).1
      rw [hw, hfun, hc]
    · have hfun : (fun y => walk H 1 j (advance 1 x y) (tailPay (fun _ σ => a * B σ) y))
          = fun y => a * walk H 1 j (advance 1 x y) (tailPay (fun _ => B) y) := by
        funext y
        exact (ih hj' (advance 1 x y) a B).2
      rw [hw, hw, hfun, tilt_mul_left_aux]

public theorem auxPathWalkScale : Parisi.auxPathWalkScaleStatement := by
  intro _ d L hA H j hj x a
  exact ⟨(walk_scale_aux hA H j hj x a (fun _ => 0)).1,
    fun B => (walk_scale_aux hA H j hj x a B).2⟩

end Parisi.AuxPath.Proofs
