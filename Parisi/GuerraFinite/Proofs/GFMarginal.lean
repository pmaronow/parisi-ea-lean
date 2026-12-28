module
public import Parisi.GuerraFinite.Statements.Cuts

namespace Parisi.GuerraFinite.Proofs

private lemma gfSqNorm_eq_lin_self {J : Type} [Fintype J] (a : J → ℝ) :
    Parisi.Local.sqNorm a = Parisi.Local.lin a a := by
  unfold Parisi.Local.sqNorm Parisi.Local.lin
  exact Finset.sum_congr rfl fun i _ => pow_two (a i)

private lemma gfMeasurable_lin {J : Type} [Fintype J] (a : J → ℝ) :
    Measurable (Parisi.Local.lin a) := by
  unfold Parisi.Local.lin
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

private lemma gfRow {Ω X : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (H : Ω → X → ℝ) (C : X → X → ℝ) (hImg : Parisi.GFImage μ H C) (x : X) :
    ∃ (J : Type) (_ : Fintype J) (u : Ω → J → ℝ) (a : J → ℝ),
      Measurable u ∧ μ.map u = (Parisi.iid J).toMeasure ∧
      (∀ ω, H ω x = Parisi.Local.lin a (u ω)) ∧ Parisi.Local.lin a a = C x x := by
  obtain ⟨J, hJ, u, a, hu, hmap, hH, hC⟩ := hImg Unit (fun _ => x)
  exact ⟨J, hJ, u, a (), hu, hmap, fun ω => hH ω (), hC () ()⟩

public theorem GFMarginal : Parisi.GFMarginalStatement := by
  unfold Parisi.GFMarginalStatement
  intro hG X Ω _ _ _ _ μ H C d hImg hdiag
  unfold Parisi.Contracts.GaussianStatement at hG
  obtain ⟨-, -, -, h4, -⟩ := hG

  have hsection : ∀ x : X, Measurable (fun ω => H ω x) := by
    intro x
    obtain ⟨J, hJ, u, a, hu, -, hH, -⟩ := gfRow μ H C hImg x
    have hfun : (fun ω => H ω x) = Parisi.Local.lin a ∘ u := funext hH
    rw [hfun]
    exact (gfMeasurable_lin a).comp hu
  unfold Parisi.GFHasMarginals
  refine ⟨?_, ?_⟩
  ·
    exact measurable_from_prod_countable_left hsection
  · intro x
    obtain ⟨J, hJ, u, a, hu, hmap, hH, hC⟩ := gfRow μ H C hImg x
    have hfun : (fun ω => H ω x) = Parisi.Local.lin a ∘ u := funext hH
    have hvar : Parisi.Local.sqNorm a = d :=
      (gfSqNorm_eq_lin_self a).trans (hC.trans (hdiag x))
    rw [hfun, ← MeasureTheory.Measure.map_map (gfMeasurable_lin a) hu, hmap,
      (h4 J a a).1, hvar]

end Parisi.GuerraFinite.Proofs
