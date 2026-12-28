module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma treeLaw_isProb (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) := by
  unfold Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private lemma amp_aux_eq (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.Spatial.amp d L .auxiliary ∅ = fun _ => (1 : ℝ) := by
  funext z
  simp [Parisi.Spatial.amp]

private lemma sq_norm_le_one {a : ℝ} (h : |a| ≤ 1) : ‖a ^ 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg a) h

public theorem auxPathRespFubini : Parisi.auxPathRespFubiniStatement := by
  unfold Parisi.auxPathRespFubiniStatement
  intro p d L x y M J hM hbd hrep hJ
  have := treeLaw_isProb d L
  have hsq : Measurable (fun e : Parisi.Spatial.Env d L => M e ^ 2) := hM.pow_const 2
  have hsqb : ∀ e : Parisi.Spatial.Env d L, ‖M e ^ 2‖ ≤ 1 :=
    fun e => sq_norm_le_one (hbd e)

  have hint : Integrable (fun e : Parisi.Spatial.Env d L => M e ^ 2)
      ((Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure.prod
        (Parisi.Spatial.treeLaw d L)) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hsq.aestronglyMeasurable (ae_of_all _ hsqb)

  have hexp : Parisi.Spatial.expect p .auxiliary ∅
      (fun σ => Parisi.u σ 0 1 x * Parisi.u σ 0 1 y)
      = ∫ e, M e ^ 2 ∂(Parisi.Spatial.ambient d L) := by
    unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
    rw [amp_aux_eq d L]
    congr 1
    funext e
    exact hrep e

  have hFub : ∫ e, M e ^ 2 ∂(Parisi.Spatial.ambient d L)
      = ∫ ω, ∫ τ, M (ω, τ) ^ 2 ∂(Parisi.Spatial.treeLaw d L)
          ∂(Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure :=
    integral_prod (fun e : Parisi.Spatial.Env d L => M e ^ 2) hint

  have hI : StronglyMeasurable (fun ω : Parisi.Noise (Parisi.Torus d L) =>
      ∫ τ, M (ω, τ) ^ 2 ∂(Parisi.Spatial.treeLaw d L)) :=
    StronglyMeasurable.integral_prod_right'
      (f := fun e : Parisi.Spatial.Env d L => M e ^ 2) hsq.stronglyMeasurable
  have hIbd : ∀ ω : Parisi.Noise (Parisi.Torus d L),
      ‖∫ τ, M (ω, τ) ^ 2 ∂(Parisi.Spatial.treeLaw d L)‖ ≤ 1 := by
    intro ω
    have h := norm_integral_le_of_norm_le_const (μ := Parisi.Spatial.treeLaw d L) (C := 1)
      (f := fun τ => M (ω, τ) ^ 2) (ae_of_all _ fun τ => hsqb (ω, τ))
    simpa using h
  have hJfun : J = fun ω => 1 - ∫ τ, M (ω, τ) ^ 2 ∂(Parisi.Spatial.treeLaw d L) :=
    funext hJ
  have hJint : Integrable J (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure := by
    rw [hJfun]
    refine Integrable.mono' (integrable_const (2 : ℝ))
      (stronglyMeasurable_const.sub hI).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h1 := hIbd ω
    rw [Real.norm_eq_abs] at h1 ⊢
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith

  refine ⟨hJint, ?_⟩
  rw [hexp, hFub]
  congr 1
  funext ω
  rw [hJ ω]
  ring

end Parisi.AuxPath.Proofs
