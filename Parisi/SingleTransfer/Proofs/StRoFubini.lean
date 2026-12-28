module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST MeasureTheory

variable {d : Parisi.Dim} {L : Parisi.Side}

private instance stRo_isProb : IsProbabilityMeasure (μ d L) := by
  unfold μ
  infer_instance

private theorem stRo_rot_measurable (Z : Finset (Col d L)) (u : ℝ) :
    Measurable (fun p : W d L × W d L => rot Z u p.1 p.2) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ Z
  · simp only [rot, hi, ite_true]
    fun_prop
  · simp only [rot, hi, ite_false]
    fun_prop

private theorem stRo_section_measurable {f : Obs d L} (hf : Measurable (Function.uncurry f))
    (Z : Finset (Col d L)) (u : ℝ) (w : W d L) (σ : X d L) :
    Measurable (fun y : W d L => f (rot Z u w y) σ) := by
  have h1 : Measurable (fun y : W d L => (rot Z u w y, σ)) :=
    ((stRo_rot_measurable Z u).comp measurable_prodMk_left).prodMk measurable_const
  exact hf.comp h1

private theorem stRo_section_integrable {f : Obs d L} (hf : Measurable (Function.uncurry f))
    {B : ℝ} (hB : ∀ w σ, |f w σ| ≤ B) (Z : Finset (Col d L)) (u : ℝ) (w : W d L)
    (σ : X d L) :
    Integrable (fun y : W d L => f (rot Z u w y) σ) (μ d L) :=
  Integrable.of_bound (stRo_section_measurable hf Z u w σ).aestronglyMeasurable B
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hB _ _)

private theorem stRo_integrand_measurable {P f : Obs d L} (Z : Finset (Col d L)) (u : ℝ)
    (hPm : ∀ σ, Measurable fun w => P w σ) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x : W d L × W d L => ∑ σ : X d L, P x.1 σ * f (rot Z u x.1 x.2) σ) := by
  refine Finset.measurable_sum _ fun σ _ => ?_
  have h2 : Measurable (fun x : W d L × W d L => f (rot Z u x.1 x.2) σ) :=
    hf.comp (((stRo_rot_measurable Z u).prodMk (measurable_const (a := σ))))
  exact ((hPm σ).comp measurable_fst).mul h2

private theorem stRo_weighted_sum_le {ι : Type} [Fintype ι] (p g : ι → ℝ) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hg : ∀ i, |g i| ≤ B) :
    |∑ i, p i * g i| ≤ |B| := by
  calc |∑ i, p i * g i| ≤ ∑ i, |p i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * |g i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hp i)]
    _ ≤ ∑ i, p i * |B| :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ((hg i).trans (le_abs_self B)) (hp i)
    _ = |B| := by
        rw [← Finset.sum_mul, hsum, one_mul]

public theorem StRoFubini : Parisi.StRoFubiniStatement := by
  intro d L Z u P f hP hf hb
  obtain ⟨hPm, hProw⟩ := hP
  obtain ⟨B, hB⟩ := hb
  have hrow : ∀ w : W d L, (∀ σ, 0 < P w σ) ∧ ∑ σ, P w σ = 1 := fun w => hProw w
  have hnn : ∀ (w : W d L) (σ : X d L), 0 ≤ P w σ := fun w σ => ((hrow w).1 σ).le
  have hint : ∀ (w : W d L) (σ : X d L),
      Integrable (fun y : W d L => P w σ * f (rot Z u w y) σ) (μ d L) :=
    fun w σ => (stRo_section_integrable hf hB Z u w σ).const_mul (P w σ)

  have hinner : ∀ w : W d L,
      roMean (P w) (stSmooth Z u f w) =
        ∫ y, ∑ σ, P w σ * f (rot Z u w y) σ ∂μ d L := by
    intro w
    unfold roMean
    rw [integral_finsetSum _ (fun σ _ => hint w σ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (integral_const_mul (P w σ) (fun y => f (rot Z u w y) σ)).symm

  have hG : Integrable
      (fun x : W d L × W d L => ∑ σ, P x.1 σ * f (rot Z u x.1 x.2) σ)
      ((μ d L).prod (μ d L)) :=
    Integrable.of_bound (stRo_integrand_measurable Z u hPm hf).aestronglyMeasurable |B|
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact stRo_weighted_sum_le _ _ B (fun σ => hnn _ _) (hrow x.1).2
          (fun σ => hB _ _))
  unfold roFixed
  calc ∫ w, roMean (P w) (stSmooth Z u f w) ∂μ d L
      = ∫ w, ∫ y, ∑ σ, P w σ * f (rot Z u w y) σ ∂μ d L ∂μ d L :=
        integral_congr_ae (ae_of_all _ hinner)
    _ = ∫ x : W d L × W d L, ∑ σ, P x.1 σ * f (rot Z u x.1 x.2) σ
          ∂((μ d L).prod (μ d L)) :=
        (integral_prod _ hG).symm
    _ = ∫ x : RoPair d L, roMean (P x.1) (f (roSwap Z u x).1) ∂roLaw d L := rfl

end Parisi.SingleTransfer.Proofs
