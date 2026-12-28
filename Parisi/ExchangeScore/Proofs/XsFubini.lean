module
public import Parisi.ExchangeScore.Statements.Tree

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory
open Spatial Contracts

variable {d : Dim} {L : Side}

private lemma xsMean_abs_le (G : Law (XsSpin d L)) (U : Test d L) (M : ℝ)
    (hM : ∀ σ, |U σ| ≤ M) : |xsMean G U| ≤ M := by
  unfold xsMean
  rw [← Real.norm_eq_abs]
  have hb : ∀ σ, ‖U σ‖ ≤ M := fun σ => by
    rw [Real.norm_eq_abs]
    exact hM σ
  have h := norm_integral_le_of_norm_le_const (μ := (replicas G).toMeasure) (f := U) (C := M)
    (Filter.Eventually.of_forall hb)
  simpa using h

private lemma xsSample_abs_le (p : Parameters) (K : Mat d L) (i : System)
    (B : Finset (Torus d L)) (U : Test d L) (M : ℝ)
    (hM : ∀ σ, |U σ| ≤ M) (ω : Env d L) : |xsSample p K i B U ω| ≤ M := by
  unfold xsSample
  exact xsMean_abs_le _ U M hM

private lemma integral_abs_le_of_bound {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (g : α → ℝ) (M : ℝ) (hg : ∀ z, |g z| ≤ M) :
    |∫ z, g z ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  have hb : ∀ z, ‖g z‖ ≤ M := fun z => by
    rw [Real.norm_eq_abs]
    exact hg z
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := M)
    (Filter.Eventually.of_forall hb)
  simpa using h

private lemma xsEval_heat_eq_sample (p : Parameters) (x s : Torus d L) (i : System)
    (B : Finset (Torus d L)) (U : Test d L)
    (hE : ∀ (θ : ℝ) (z : XsY d L) (h : XsH d L),
      xsEnergy h (Local.heatPoint (xsV p d L) (xsW p x s) θ z) =
        fun c => profileEnergy p (swappedProfile x s θ) z c + h c)
    (θ : ℝ) (z : XsY d L) (τ : Tree d L) :
    xsEval B (xsOffset i τ) U (Local.heatPoint (xsV p d L) (xsW p x s) θ z) =
      xsSample p (swappedProfile x s θ) i B U (z, τ) := by
  unfold xsEval xsSample
  rw [hE θ z (xsOffset i τ)]
  rfl

private lemma xsPathF_eq_integral (p : Parameters) (x s : Torus d L) (i : System)
    (B : Finset (Torus d L)) (U : Test d L)
    (hE : ∀ (θ : ℝ) (z : XsY d L) (h : XsH d L),
      xsEnergy h (Local.heatPoint (xsV p d L) (xsW p x s) θ z) =
        fun c => profileEnergy p (swappedProfile x s θ) z c + h c)
    (θ : ℝ) (τ : Tree d L) :
    xsPathF p i B x s U τ θ =
      ∫ z, xsSample p (swappedProfile x s θ) i B U (z, τ)
        ∂(iid (Features (Torus d L))).toMeasure := by
  unfold xsPathF xsFixed Local.heatMean
  congr 1
  funext z
  exact xsEval_heat_eq_sample p x s i B U hE θ z τ

public theorem XsFubini : Parisi.XsFubiniStatement := by
  unfold Parisi.XsFubiniStatement
  intro d L _ p i B x s U hU hS hE
  unfold xsNice at hU
  obtain ⟨-, ⟨M, hM0, hM⟩, -⟩ := hU

  have hSint : ∀ θ : ℝ, Integrable (xsSample p (swappedProfile x s θ) i B U) (ambient d L) := by
    intro θ
    have hSθ := hS θ
    unfold xsSampleOK at hSθ
    exact hSθ.2.1

  have hInt : ∀ θ : ℝ, Integrable (fun τ => xsPathF p i B x s U τ θ) (treeLaw d L) := by
    intro θ
    have h1 := hSint θ
    unfold ambient at h1
    have h2 : Integrable (fun τ => ∫ z, xsSample p (swappedProfile x s θ) i B U (z, τ)
        ∂(iid (Features (Torus d L))).toMeasure) (treeLaw d L) :=
      h1.integral_prod_right
    have hfun : (fun τ => xsPathF p i B x s U τ θ) = fun τ => ∫ z,
        xsSample p (swappedProfile x s θ) i B U (z, τ)
          ∂(iid (Features (Torus d L))).toMeasure :=
      funext fun τ => xsPathF_eq_integral p x s i B U hE θ τ
    rw [hfun]
    exact h2

  have hbd : ∀ (τ : Tree d L) (θ : ℝ), |xsPathF p i B x s U τ θ| ≤ M := by
    intro τ θ
    rw [xsPathF_eq_integral p x s i B U hE θ τ]
    exact integral_abs_le_of_bound _
      (fun z => xsSample p (swappedProfile x s θ) i B U (z, τ)) M
      (fun z => xsSample_abs_le p _ i B U M hM _)
  unfold xsMixOK
  refine ⟨hInt, ⟨M, hM0, hbd⟩, ?_⟩
  funext θ

  have hsym : along p i B x s U θ =
      ∫ τ, ∫ z, xsSample p (swappedProfile x s θ) i B U (z, τ)
        ∂(iid (Features (Torus d L))).toMeasure ∂treeLaw d L := by
    have hA : along p i B x s U θ =
        ∫ ω, xsSample p (swappedProfile x s θ) i B U ω ∂ambient d L := rfl
    rw [hA]
    unfold ambient
    exact integral_prod_symm _ (by simpa [ambient] using hSint θ)
  show along p i B x s U θ = ∫ τ, xsPathF p i B x s U τ θ ∂treeLaw d L
  rw [hsym]
  congr 1
  funext τ
  exact (xsPathF_eq_integral p x s i B U hE θ τ).symm

end Parisi.ExchangeScore.Proofs
