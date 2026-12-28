module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory Parisi Parisi.Local

private theorem continuous_gauge_noise {V : Type} [Fintype V] [DecidableEq V]
    (σ : Spin V) : Continuous (fun z : Noise V => gaugeNoise σ z) := by
  unfold gaugeNoise
  exact continuous_pi fun j => continuous_const.mul (continuous_apply j)

private theorem sensAvg_continuous_of_weights {V : Type} [Fintype V] [DecidableEq V]
    (hW : SensWeightsStatement) (a : Noise V) (h : Noise V → ℝ) (hh : Continuous h) :
    Continuous (sensAvg a h) := by
  unfold sensAvg sensThermal
  refine continuous_finsetSum _ (fun σ _ => ?_)
  exact Continuous.mul ((hW V a).1 σ) (hh.comp (continuous_gauge_noise σ))

private theorem abs_mul_le_of_bounds (L M s x y : ℝ) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hx : |x| ≤ L * s) (hy : |y| ≤ M * s) :
    |x * y| ≤ L * M * (s * s) := by
  rw [abs_mul]
  calc |x| * |y| ≤ (L * s) * (M * s) :=
        mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hL hs)
    _ = L * M * (s * s) := by ring

private theorem sqNorm_nonneg' {V : Type} [Fintype V] [DecidableEq V] (z : Noise V) :
    0 ≤ sqNorm z := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg (z i)

public theorem SensCovRegularStep : Parisi.SensCovRegularStepStatement := by
  intro hW hG hM hA V instV instD a L M f g hf hg
  have hL : 0 ≤ L := hf.1
  have hfc : Continuous f := hf.2.1
  have hgc : Continuous g := hg.2.1
  have hfbd := hG V L f hf
  have hgbd := hG V M g hg
  have hAf := hA V a L f hf
  have hAg := hA V a M g hg
  have hAfg : Continuous (sensAvg a (fun y => f y * g y)) :=
    sensAvg_continuous_of_weights hW a _ (hfc.mul hgc)

  have hbound : ∀ z : Noise V, |sensCov a f g z| ≤ 2 * L * M * sqNorm z := by
    intro z
    have hs : 0 ≤ Real.sqrt (sqNorm z) := Real.sqrt_nonneg _
    have hss : Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z) = sqNorm z :=
      Real.mul_self_sqrt (sqNorm_nonneg' z)

    have h1 : |sensAvg a (fun y => f y * g y) z| ≤
        L * M * (Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z)) := by
      have hF : ∀ σ : Spin V,
          |f (gaugeNoise σ z) * g (gaugeNoise σ z)| ≤
            L * M * (Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z)) :=
        fun σ => abs_mul_le_of_bounds L M _ _ _ hL hs (hfbd σ z) (hgbd σ z)
      exact ((hW V a).2 z).2.2 (fun σ => f (gaugeNoise σ z) * g (gaugeNoise σ z))
        (L * M * (Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z))) hF

    have h2 : |sensAvg a f z| ≤ L * Real.sqrt (sqNorm z) := hAf.2.2.2 z
    have h3 : |sensAvg a g z| ≤ M * Real.sqrt (sqNorm z) := hAg.2.2.2 z
    have h4 : |sensAvg a f z * sensAvg a g z| ≤
        L * M * (Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z)) :=
      abs_mul_le_of_bounds L M _ _ _ hL hs h2 h3
    rw [hss] at h1 h4
    have ha := abs_le.mp h1
    have hb := abs_le.mp h4
    unfold sensCov
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

  have hcont : Continuous (sensCov a f g) := by
    unfold sensCov
    exact hAfg.sub (hAf.1.mul hAg.1)

  have hint : Integrable (sensCov a f g) (sensNoise V) := by
    have hsq : Integrable (fun z : Noise V => sqNorm z) (sensNoise V) :=
      (hM (Features V)).2
    refine Integrable.mono' (hsq.const_mul (2 * L * M)) hcont.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact hbound z
  exact ⟨hcont, hint, hbound⟩

end Parisi.Sensitivity.Proofs
