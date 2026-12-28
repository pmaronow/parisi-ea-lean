module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open Parisi

private lemma feature_sq_eq_one {V : Type} (σ : Spin V) (j : Features V)
    (hS : ∀ (W : Type) (τ : Spin W) (k : Features W), |feature τ k| = 1) :
    feature σ j ^ 2 = 1 := by
  have h2 := sq_abs (feature σ j)
  rw [hS V σ j, one_pow] at h2
  exact h2.symm

private lemma sqNorm_gaugeNoise_eq {V : Type} [Fintype V] [DecidableEq V]
    (σ : Spin V) (z : Noise V)
    (hs : ∀ j : Features V, feature σ j ^ 2 = 1) :
    Parisi.Local.sqNorm (Parisi.Local.gaugeNoise σ z) = Parisi.Local.sqNorm z := by
  unfold Parisi.Local.sqNorm Parisi.Local.gaugeNoise
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, hs j, one_mul]

private lemma sq_le_of_lip {V : Type} [Fintype V] [DecidableEq V]
    (L : ℝ) (f : Noise V → ℝ) (hT : SensTest L f) (x : Noise V) :
    (f x) ^ 2 ≤ L ^ 2 * Parisi.Local.sqNorm x := by
  have hT' : 0 ≤ L ∧ Continuous f ∧ f 0 = 0 ∧ Parisi.Local.lip L f := hT
  obtain ⟨_, _, hf0, hlip⟩ := hT'
  have h := hlip x 0
  rw [hf0, sub_zero, sub_zero] at h
  exact h

private lemma gauge_size_bound {V : Type} [Fintype V] [DecidableEq V]
    (L : ℝ) (f : Noise V → ℝ) (hT : SensTest L f) (σ : Spin V) (z : Noise V)
    (hs : ∀ j : Features V, feature σ j ^ 2 = 1) :
    |f (Parisi.Local.gaugeNoise σ z)| ≤ L * Real.sqrt (Parisi.Local.sqNorm z) := by
  have hT' : 0 ≤ L ∧ Continuous f ∧ f 0 = 0 ∧ Parisi.Local.lip L f := hT
  have hL : 0 ≤ L := hT'.1
  have h1 : (f (Parisi.Local.gaugeNoise σ z)) ^ 2 ≤ L ^ 2 * Parisi.Local.sqNorm z := by
    have h := sq_le_of_lip L f hT (Parisi.Local.gaugeNoise σ z)
    rwa [sqNorm_gaugeNoise_eq σ z hs] at h
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((f (Parisi.Local.gaugeNoise σ z)) ^ 2)
      ≤ Real.sqrt (L ^ 2 * Parisi.Local.sqNorm z) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (L ^ 2) * Real.sqrt (Parisi.Local.sqNorm z) :=
        Real.sqrt_mul (sq_nonneg L) _
    _ = L * Real.sqrt (Parisi.Local.sqNorm z) := by rw [Real.sqrt_sq hL]

public theorem SensGaugeSizeStep : Parisi.SensGaugeSizeStepStatement := by
  unfold Parisi.SensGaugeSizeStepStatement Parisi.SensGaugeSizeStatement
  intro hSigns V _ _ L f hT σ z
  have hS : ∀ (W : Type) (τ : Spin W) (k : Features W), |feature τ k| = 1 := hSigns
  exact gauge_size_bound L f hT σ z (fun j => feature_sq_eq_one σ j hS)

end Parisi.Sensitivity.Proofs
