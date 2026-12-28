module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem sgl_expect_eq (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Test d L) :
    expect p i B F = ∫ ω, ∫ σ, F σ ∂(sgLaw p i B ω).toMeasure ∂(ambient d L) :=
  rfl

private theorem sgl_inner (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Test d L) {I : Type} (s : Finset I) (c : I → ℝ) (U : I → Test d L) (ω : Env d L)
    (hpin : ∀ᵐ σ ∂(sgLaw p i B ω).toMeasure, sgPinned B σ)
    (hU : ∀ t ∈ s, Integrable (U t) (sgLaw p i B ω).toMeasure)
    (hlin : ∀ σ, sgPinned B σ → F σ = ∑ t ∈ s, c t * U t σ) :
    ∫ σ, F σ ∂(sgLaw p i B ω).toMeasure
      = ∑ t ∈ s, c t * ∫ σ, U t σ ∂(sgLaw p i B ω).toMeasure := by
  have hae : F =ᵐ[(sgLaw p i B ω).toMeasure] (fun σ => ∑ t ∈ s, c t * U t σ) := by
    filter_upwards [hpin] with σ hσ
    exact hlin σ hσ
  rw [integral_congr_ae hae]
  rw [integral_finsetSum s (f := fun t σ => c t * U t σ)
    (fun t ht => (hU t ht).const_mul (c t))]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact integral_const_mul (c t) (fun σ => U t σ)

private theorem sgl_outer (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Test d L) {I : Type} (s : Finset I) (c : I → ℝ) (U : I → Test d L)
    (hpin : ∀ ω, ∀ᵐ σ ∂(sgLaw p i B ω).toMeasure, sgPinned B σ)
    (hU : ∀ t ∈ s, sgIntegrals p i B (U t))
    (hlin : ∀ σ, sgPinned B σ → F σ = ∑ t ∈ s, c t * U t σ) :
    expect p i B F = ∑ t ∈ s, c t * expect p i B (U t) := by
  have hinner : ∀ ω, ∫ σ, F σ ∂(sgLaw p i B ω).toMeasure
      = ∑ t ∈ s, c t * ∫ σ, U t σ ∂(sgLaw p i B ω).toMeasure := fun ω =>
    sgl_inner p i B F s c U ω (hpin ω) (fun t ht => (hU t ht).2.1 ω) hlin
  have hfun : (fun ω => ∫ σ, F σ ∂(sgLaw p i B ω).toMeasure)
      = fun ω => ∑ t ∈ s, c t * ∫ σ, U t σ ∂(sgLaw p i B ω).toMeasure :=
    funext hinner
  rw [sgl_expect_eq p i B F, hfun]
  rw [integral_finsetSum s
    (f := fun t ω => c t * ∫ σ, U t σ ∂(sgLaw p i B ω).toMeasure)
    (fun t ht => (hU t ht).2.2.2.const_mul (c t))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sgl_expect_eq p i B (U t)]
  exact integral_const_mul (c t) (fun ω => ∫ σ, U t σ ∂(sgLaw p i B ω).toMeasure)

public theorem sgLinear : Parisi.sgLinearStatement := by
  intro p d L i B F I s c U hpin _hF hU hlin
  exact sgl_outer p i B F s c U hpin hU hlin

end Parisi.StarGeometry.Proofs
