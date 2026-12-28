module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory Set
open Parisi

private lemma sensIid_eq_pi (I : Type) [Fintype I] :
    (iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) := by
  have h : (iid I).toMeasure = Measure.infinitePi (fun _ : I => gaussianReal 0 1) := rfl
  rw [h, Measure.infinitePi_eq_pi]

private lemma sensPreimage_rect (I : Type) [DecidableEq I] (j : I) (s : I → Set ℝ) :
    (fun y : (I → ℝ) × ℝ => Function.update y.1 j y.2) ⁻¹' (Set.pi Set.univ s) =
      (Set.pi Set.univ (Function.update s j Set.univ)) ×ˢ (s j) := by
  ext ⟨x, t⟩
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp
      · have hi := h i
        rw [Function.update_of_ne hij] at hi
        rw [Function.update_of_ne hij]
        exact hi
    · have hj := h j
      rwa [Function.update_self] at hj
  · rintro ⟨h1, h2⟩ i
    by_cases hij : i = j
    · subst hij
      simpa using h2
    · have hi := h1 i
      rw [Function.update_of_ne hij] at hi
      rw [Function.update_of_ne hij]
      exact hi

private lemma sensRect_mass (I : Type) [Fintype I] [DecidableEq I] (j : I) (s : I → Set ℝ) :
    ((Measure.pi (fun _ : I => gaussianReal 0 1)).prod (gaussianReal 0 1))
        ((fun y : (I → ℝ) × ℝ => Function.update y.1 j y.2) ⁻¹' (Set.pi Set.univ s)) =
      ∏ i, gaussianReal 0 1 (s i) := by
  rw [sensPreimage_rect I j s, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ i, gaussianReal 0 1 (Function.update s j Set.univ i) =
      ∏ i ∈ Finset.univ.erase j, gaussianReal 0 1 (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
      measure_univ, one_mul]
    exact Finset.prod_congr rfl
      (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [hprod, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun i => gaussianReal 0 1 (s i)) (Finset.mem_univ j)

private lemma sensRefresh_map (I : Type) [Fintype I] [DecidableEq I] (j : I) :
    ((Measure.pi (fun _ : I => gaussianReal 0 1)).prod (gaussianReal 0 1)).map
        (fun y : (I → ℝ) × ℝ => Function.update y.1 j y.2) =
      Measure.pi (fun _ : I => gaussianReal 0 1) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_update' (X := fun _ : I => ℝ) (a := j))
    (MeasurableSet.univ_pi hs)]
  exact sensRect_mass I j s

public theorem SensRefresh : Parisi.SensRefreshStatement := by
  unfold Parisi.SensRefreshStatement
  intro I _ _ j
  refine ⟨measurable_update' (X := fun _ : I => ℝ) (a := j), ?_⟩
  rw [sensIid_eq_pi I]
  unfold Parisi.standard
  exact sensRefresh_map I j

end Parisi.Sensitivity.Proofs
