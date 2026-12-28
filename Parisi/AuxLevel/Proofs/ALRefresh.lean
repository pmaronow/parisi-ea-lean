module
public import Parisi.AuxLevel.Statements.Gaussian

namespace Parisi.AuxLevel.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq (J : Type) [Fintype J] :
    (Parisi.iid J).toMeasure = Measure.pi (fun _ : J => gaussianReal 0 1) := by
  change Measure.infinitePi (fun _ : J => gaussianReal 0 1) = _
  exact Measure.infinitePi_eq_pi (fun _ : J => gaussianReal 0 1)

private lemma preimage_update_rect {J : Type} [DecidableEq J] (i : J) (s : J → Set ℝ) :
    (fun z : (J → ℝ) × ℝ => Function.update z.1 i z.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
  ext ⟨x, t⟩
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact Set.mem_univ _
      · have hj' := h j
        rw [Function.update_of_ne hj] at hj'
        rw [Function.update_of_ne hj]
        exact hj'
    · have hi := h i
      rw [Function.update_self] at hi
      exact hi
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact h2
    · have hj' := h1 j
      rw [Function.update_of_ne hj] at hj'
      rw [Function.update_of_ne hj]
      exact hj'

private lemma map_update_gaussian (J : Type) [Fintype J] [DecidableEq J] (i : J) :
    Measure.map (fun z : (J → ℝ) × ℝ => Function.update z.1 i z.2)
        ((Measure.pi (fun _ : J => gaussianReal 0 1)).prod (gaussianReal 0 1)) =
      Measure.pi (fun _ : J => gaussianReal 0 1) := by
  have hf : Measurable (fun z : (J → ℝ) × ℝ => Function.update z.1 i z.2) :=
    measurable_update'
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hf (MeasurableSet.univ_pi fun j => hs j), preimage_update_rect i s,
    Measure.prod_prod, Measure.pi_pi]
  have h1 : ∏ j, gaussianReal 0 1 (Function.update s i Set.univ j)
      = ∏ j ∈ Finset.univ.erase i, gaussianReal 0 1 (s j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, measure_univ,
      mul_one]
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

public theorem ALRefresh : Parisi.ALRefreshStatement := by
  intro J _ _ i
  unfold Parisi.alRefresh
  refine ⟨measurable_update', ?_⟩
  rw [iid_toMeasure_eq J, show Parisi.standard = gaussianReal 0 1 from rfl]
  exact map_update_gaussian J i

end Parisi.AuxLevel.Proofs
