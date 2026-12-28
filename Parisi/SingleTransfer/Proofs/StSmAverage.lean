module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma mu_isProb (d : Dim) (L : Side) : IsProbabilityMeasure (Parisi.ST.μ d L) := by
  unfold Parisi.ST.μ
  infer_instance

private lemma rot_fst_measurePreserving (d : Dim) (L : Side)
    (Z : Finset (Parisi.ST.Col d L)) (θ : ℝ)
    (hΦ : MeasurePreserving (fun x : Parisi.ST.W d L × Parisi.ST.W d L =>
        (Parisi.ST.rot Z θ x.1 x.2, Parisi.ST.companion Z θ x.1 x.2))
      ((Parisi.ST.μ d L).prod (Parisi.ST.μ d L)) ((Parisi.ST.μ d L).prod (Parisi.ST.μ d L))) :
    MeasurePreserving (fun x : Parisi.ST.W d L × Parisi.ST.W d L => Parisi.ST.rot Z θ x.1 x.2)
      ((Parisi.ST.μ d L).prod (Parisi.ST.μ d L)) (Parisi.ST.μ d L) := by
  have := mu_isProb d L
  exact (measurePreserving_fst (μ := Parisi.ST.μ d L) (ν := Parisi.ST.μ d L)).comp hΦ

private lemma integral_rot_prod (d : Dim) (L : Side)
    (Z : Finset (Parisi.ST.Col d L)) (θ : ℝ) (f : Parisi.ST.Obs d L)
    (hΨ : MeasurePreserving (fun x : Parisi.ST.W d L × Parisi.ST.W d L =>
        Parisi.ST.rot Z θ x.1 x.2)
      ((Parisi.ST.μ d L).prod (Parisi.ST.μ d L)) (Parisi.ST.μ d L))
    (hmx : Measurable (Parisi.ST.mx f)) :
    ∫ x, Parisi.ST.mx f (Parisi.ST.rot Z θ x.1 x.2) ^ 2
        ∂((Parisi.ST.μ d L).prod (Parisi.ST.μ d L))
      = ∫ u, Parisi.ST.mx f u ^ 2 ∂(Parisi.ST.μ d L) := by
  have h := integral_map (μ := (Parisi.ST.μ d L).prod (Parisi.ST.μ d L))
    (φ := fun x : Parisi.ST.W d L × Parisi.ST.W d L => Parisi.ST.rot Z θ x.1 x.2)
    (f := fun u => Parisi.ST.mx f u ^ 2)
    hΨ.measurable.aemeasurable (hmx.pow_const 2).aestronglyMeasurable
  rw [hΨ.map_eq] at h
  exact h.symm

public theorem StSmAverage : Parisi.StSmAverageStatement := by
  intro d L Z θ f hmx hint hΦ
  have := mu_isProb d L
  have hΨ := rot_fst_measurePreserving d L Z θ hΦ
  have hsq : Integrable (fun x : Parisi.ST.W d L × Parisi.ST.W d L =>
      Parisi.ST.mx f (Parisi.ST.rot Z θ x.1 x.2) ^ 2)
      ((Parisi.ST.μ d L).prod (Parisi.ST.μ d L)) :=
    hΨ.integrable_comp_of_integrable hint
  have hinner : Integrable (fun w => ∫ y, Parisi.ST.mx f (Parisi.ST.rot Z θ w y) ^ 2
      ∂(Parisi.ST.μ d L)) (Parisi.ST.μ d L) :=
    hsq.integral_prod_left
  have hmaj : Parisi.ST.Sm.majorant Z θ f = fun w => Parisi.ST.Sm.ratio θ ^ 2 *
      ∫ y, Parisi.ST.mx f (Parisi.ST.rot Z θ w y) ^ 2 ∂(Parisi.ST.μ d L) := rfl
  refine ⟨?_, ?_⟩
  · rw [hmaj]
    exact hinner.const_mul _
  · calc ∫ w, Parisi.ST.Sm.majorant Z θ f w ∂(Parisi.ST.μ d L)
        = ∫ w, Parisi.ST.Sm.ratio θ ^ 2 * ∫ y, Parisi.ST.mx f (Parisi.ST.rot Z θ w y) ^ 2
            ∂(Parisi.ST.μ d L) ∂(Parisi.ST.μ d L) := by rw [hmaj]
      _ = Parisi.ST.Sm.ratio θ ^ 2 * ∫ w, ∫ y, Parisi.ST.mx f (Parisi.ST.rot Z θ w y) ^ 2
            ∂(Parisi.ST.μ d L) ∂(Parisi.ST.μ d L) := integral_const_mul _ _
      _ = Parisi.ST.Sm.ratio θ ^ 2 * ∫ x, Parisi.ST.mx f (Parisi.ST.rot Z θ x.1 x.2) ^ 2
            ∂((Parisi.ST.μ d L).prod (Parisi.ST.μ d L)) := by
          rw [integral_prod _ hsq]
      _ = Parisi.ST.Sm.ratio θ ^ 2 * ∫ u, Parisi.ST.mx f u ^ 2 ∂(Parisi.ST.μ d L) := by
          rw [integral_rot_prod d L Z θ f hΨ hmx]

end Parisi.SingleTransfer.Proofs
