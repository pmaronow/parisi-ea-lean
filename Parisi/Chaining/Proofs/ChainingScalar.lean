module
public import Parisi.Chaining.Statements.Gaussian

namespace Parisi.Chaining.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma lin_measurable_aux {J : Type} [Fintype J] (a : J → ℝ) :
    Measurable (Parisi.Local.lin a) := by
  unfold Parisi.Local.lin
  exact Finset.measurable_fun_sum Finset.univ
    (fun i _ => measurable_const.mul (measurable_pi_apply i))

private lemma lin_map_aux (hG : Parisi.Contracts.GaussianStatement) {J : Type} [Fintype J]
    (a : J → ℝ) :
    (Parisi.iid J).toMeasure.map (Parisi.Local.lin a) =
      gaussianReal 0 (Parisi.Local.sqNorm a).toNNReal := by
  unfold Parisi.Contracts.GaussianStatement at hG
  exact (hG.2.2.2.1 J a a).1

private lemma lin_memLp_aux (hG : Parisi.Contracts.GaussianStatement) {J : Type} [Fintype J]
    (a : J → ℝ) : MemLp (Parisi.Local.lin a) 2 (Parisi.iid J).toMeasure := by
  have hid : MemLp (id : ℝ → ℝ) 2 ((Parisi.iid J).toMeasure.map (Parisi.Local.lin a)) := by
    rw [lin_map_aux hG a]
    exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hcomp := MemLp.comp_of_map hid (lin_measurable_aux a).aemeasurable
  exact hcomp

private lemma lin_integral_aux (hG : Parisi.Contracts.GaussianStatement) {J : Type}
    [Fintype J] (a : J → ℝ) :
    (∫ g, Parisi.Local.lin a g ∂(Parisi.iid J).toMeasure) = 0 := by
  have h1 : (∫ y, y ∂((Parisi.iid J).toMeasure.map (Parisi.Local.lin a))) =
      ∫ g, Parisi.Local.lin a g ∂(Parisi.iid J).toMeasure :=
    integral_map (lin_measurable_aux a).aemeasurable measurable_id.aestronglyMeasurable
  rw [lin_map_aux hG a, integral_id_gaussianReal] at h1
  exact h1.symm

public theorem ChainingScalar : Parisi.ChainingScalarStatement := by
  intro hG J _hJ a
  have hmeas : Measurable (Parisi.Local.lin a) := lin_measurable_aux a
  have hmemLp : MemLp (Parisi.Local.lin a) 2 (Parisi.iid J).toMeasure := lin_memLp_aux hG a
  have hint : Integrable (Parisi.Local.lin a) (Parisi.iid J).toMeasure :=
    MemLp.integrable (by norm_num) hmemLp
  exact ⟨hmeas, hmemLp, hint, lin_integral_aux hG a⟩

end Parisi.Chaining.Proofs
