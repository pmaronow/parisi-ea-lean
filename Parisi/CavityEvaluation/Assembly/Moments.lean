module
public import Parisi.CavityEvaluation.Statements.Moments
public import Parisi.CavityEvaluation.Assembly.Transfer

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

theorem ceScalarExp_of_mgf : ceScalarExpStatement := by
  intro v a ha
  refine ⟨integrable_exp_mul_gaussianReal a, ?_⟩
  change mgf id (gaussianReal 0 v) a = _
  simp only [mgf_id_gaussianReal, ha, zero_mul, zero_add]
  congr 1
  ring

theorem ceBlockExp_of_oneLaw (hm : ceBlockMeasurableStatement)
    (hl : ceOneLawStatement) (hs : ceScalarExpStatement)
    (hproj : ceProjectionStatement) (hmean : ceMeanMeasurableStatement) :
    ceBlockExpStatement := by
  intro p C P hP a ha
  let F := fun x : Fin 1 → ℝ => ceExp a (x 0)
  let D := Real.exp (2 * p.t * C)
  have hF : Measurable F := by unfold F ceExp; fun_prop
  have h : ∀ᵐ R ∂P.toMeasure, Integrable F (ceBlock p 1 R) ∧
      (∫ x, F x ∂ceBlock p 1 R) ≤ D := by
    filter_upwards [hP.1] with R hR
    obtain ⟨v, hv, he⟩ := hl p C R hR
    obtain ⟨hi, heq⟩ := hproj _ _ _ _ he (ceExp a) (by unfold ceExp; fun_prop)
    obtain ⟨ht, hg⟩ := hs v a ha
    refine ⟨hi.mpr ht, (heq.trans hg).le.trans (Real.exp_le_exp.mpr ?_)⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by norm_num)
  have hb := h.mono fun _ hr => hr.2
  have hi : Integrable (fun R => ∫ x, F x ∂ceBlock p 1 R) P.toMeasure := by
    apply (integrable_const D).mono' (hmean _ _ _ (hm p 1 C) F hF).aestronglyMeasurable
    filter_upwards [hb] with R hr
    rw [Real.norm_of_nonneg (integral_nonneg (f := F) (fun _ => (Real.exp_pos _).le))]
    exact hr
  refine ⟨h.mono fun _ hr => hr.1, hi, ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae hi (integrable_const D) hb

theorem ceExpMixture_of_transfer (hb : ceBlockMeasurableStatement)
    (ht : ceProductMeasurableStatement) (hr : ReplicasStatement)
    (htr : ceTransferStatement) (hp : ceProjectionStatement)
    (hg : ceBlockExpStatement) : ceExpMixtureStatement := by
  intro p C P Q hP hPQ a ha
  obtain ⟨hi, ho, hle⟩ := hg p C P hP a ha
  let F := fun x : Fin 1 → ℝ => ceExp a (x 0)
  obtain ⟨hi', ho', he⟩ := htr _ _ _ P.toMeasure Q.toMeasure (ceBlock p 1) (ceProduct 1)
    (hb p 1 C) (ht hr 1) (hPQ 1 Nat.one_pos) F (by unfold F ceExp; fun_prop)
    (fun _ => (Real.exp_pos _).le) hi ho
  have hm : Measurable (ceExp a) := by unfold ceExp; fun_prop
  have hj (ν : Law ℝ) := hp _ (ceProduct 1 ν) ν.toMeasure (fun x => x 0)
    (measurePreserving_eval (fun _ : Fin 1 => ν.toMeasure) 0) (ceExp a) hm
  have eq : (fun ν => ∫ x, F x ∂ceProduct 1 ν) =
      (fun ν : Law ℝ => ∫ y, ceExp a y ∂ν.toMeasure) := funext fun ν => (hj ν).2
  rw [eq] at ho' he
  exact ⟨hi'.mono fun ν hν => (hj ν).1.mp hν, ho', he.le.trans hle⟩

theorem ceEnvelopeMixture_of_exp (he : ceExpMixtureStatement) :
    ceEnvelopeMixtureStatement := by
  intro p C P Q hP hPQ
  obtain ⟨hi, ho, hle⟩ := he p C P Q hP hPQ 2 (by norm_num)
  obtain ⟨hi', ho', hle'⟩ := he p C P Q hP hPQ (-2) (by norm_num)
  have hs : ceBudget =ᵐ[Q.toMeasure] fun ν =>
      (∫ y, ceExp 2 y ∂ν.toMeasure) + (∫ y, ceExp (-2) y ∂ν.toMeasure) := by
    filter_upwards [hi, hi'] with ν hν hν' using integral_add hν hν'
  refine ⟨(hi.and hi').mono fun _ h => h.1.add h.2, (ho.add ho').congr hs.symm, ?_⟩
  rw [integral_congr_ae hs, integral_add ho ho', two_mul]
  exact add_le_add hle hle'

end Parisi
