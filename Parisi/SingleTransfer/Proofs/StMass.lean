module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set
open Parisi Parisi.ST Parisi.Spatial Parisi.Local

private theorem spin_integral_eq (p : Parameters) (s : ℝ) (d : Dim) (L : Side)
    (τ : Spin (Torus d L))
    (h : PathSym p s (gaugeNoise τ) (signedVec τ) (spinProduct τ)) :
    ∫ z, Real.exp (pathLog p s z τ) ∂(iid (Inputs d L)).toMeasure =
      ∫ z, Real.exp (pathLog p s z (allPlus (Torus d L))) ∂(iid (Inputs d L)).toMeasure := by
  obtain ⟨⟨hmp, hemb⟩, -, hq⟩ := h
  have hτ : spinProduct τ τ = allPlus (Torus d L) := by
    funext i
    simp [spinProduct, allPlus]
  have key : ∀ z : Inputs d L → ℝ,
      pathLog p s (jointMap (gaugeNoise τ) (signedVec τ) z) (allPlus (Torus d L)) =
        pathLog p s z τ := by
    intro z
    have hz := hq z τ
    rw [hτ] at hz
    exact hz
  have hchange :
      ∫ z, Real.exp (pathLog p s z τ) ∂(iid (Inputs d L)).toMeasure =
        ∫ z, Real.exp (pathLog p s (jointMap (gaugeNoise τ) (signedVec τ) z)
          (allPlus (Torus d L))) ∂(iid (Inputs d L)).toMeasure := by
    simp only [key]
  rw [hchange]
  exact hmp.integral_comp hemb (fun y => Real.exp (pathLog p s y (allPlus (Torus d L))))

private theorem sum_spin_integrals (p : Parameters) (d : Dim) (L : Side) (s : ℝ)
    (hp : pathFacts p d L) (hm : Marginal p d L) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∑ σ : Spin (Torus d L), ∫ z, Real.exp (pathLog p s z σ) ∂(iid (Inputs d L)).toMeasure = 1 := by
  obtain ⟨hA, -⟩ := hp
  have hint : ∀ σ : Spin (Torus d L),
      Integrable (fun z : Inputs d L → ℝ => Real.exp (pathLog p s z σ))
        (iid (Inputs d L)).toMeasure :=
    fun σ => ((hA s hs).2 σ).2.2
  have hMarg : pathMean p s (fun _ _ => (1 : ℝ)) = ∫ _w, (1 : ℝ) ∂(Parisi.ST.μ d L) :=
    hm s hs (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
  have hone : ∫ _w, (1 : ℝ) ∂(Parisi.ST.μ d L) = 1 := by
    simp [Parisi.ST.μ]
  have h1 : pathMean p s (fun _ _ => (1 : ℝ)) = 1 := hMarg.trans hone
  unfold pathMean at h1
  simp only [mul_one] at h1
  rw [integral_finsetSum (Finset.univ) (f := fun σ z => Real.exp (pathLog p s z σ))
    (fun σ _ => hint σ)] at h1
  exact h1

private theorem card_mul_plus_integral (p : Parameters) (d : Dim) (L : Side) (s : ℝ)
    (hp : pathFacts p d L) (hm : Marginal p d L) (hs : s ∈ Icc (0 : ℝ) 1)
    (hg : GaugePath p d L s) :
    (Fintype.card (Spin (Torus d L)) : ℝ) *
      ∫ z, Real.exp (pathLog p s z (allPlus (Torus d L))) ∂(iid (Inputs d L)).toMeasure = 1 := by
  have hsum := sum_spin_integrals p d L s hp hm hs
  have hcons : ∑ σ : Spin (Torus d L),
      ∫ z, Real.exp (pathLog p s z σ) ∂(iid (Inputs d L)).toMeasure =
      ∑ _σ : Spin (Torus d L),
        ∫ z, Real.exp (pathLog p s z (allPlus (Torus d L))) ∂(iid (Inputs d L)).toMeasure :=
    Finset.sum_congr rfl (fun σ _ => spin_integral_eq p s d L σ (hg σ))
  rw [hcons, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum

public theorem StMass : Parisi.StMassStatement := by
  unfold Parisi.StMassStatement
  intro p d L hp hm s hs hg
  have hcard := card_mul_plus_integral p d L s hp hm hs hg
  have hI : Integrable (fun z : Inputs d L → ℝ => Real.exp (pathLog p s z (allPlus (Torus d L))))
      (iid (Inputs d L)).toMeasure := by
    obtain ⟨hA, -⟩ := hp
    exact ((hA s hs).2 (allPlus (Torus d L))).2.2
  have hint : Integrable (fun z : Inputs d L → ℝ => Parisi.ST.plusMass p d L s z)
      (iid (Inputs d L)).toMeasure := by
    unfold Parisi.ST.plusMass
    exact hI.const_mul ((Fintype.card (Spin (Torus d L)) : ℝ))
  have hnn : (0 : (Inputs d L → ℝ) → ℝ) ≤ᵐ[(iid (Inputs d L)).toMeasure]
      (fun z : Inputs d L → ℝ => Parisi.ST.plusMass p d L s z) :=
    Filter.Eventually.of_forall fun z => by
      unfold Parisi.ST.plusMass
      positivity
  have hlin := ofReal_integral_eq_lintegral_ofReal hint hnn
  have hmass : ∫ z, Parisi.ST.plusMass p d L s z ∂(iid (Inputs d L)).toMeasure = 1 := by
    unfold Parisi.ST.plusMass
    rw [integral_const_mul]
    exact hcard
  refine ⟨?_⟩
  unfold Parisi.ST.plusMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hlin, hmass,
    ENNReal.ofReal_one]

end Parisi.SingleTransfer.Proofs
