module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma measurable_reindex_overlaps (C : ℝ) (e : Equiv.Perm ℕ) :
    Measurable (fun R : Overlaps C => fun i j => R (e i) (e j)) := by
  refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
  exact (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))

private lemma measurable_reindex_sample {V : Type} (e : Equiv.Perm ℕ) :
    Measurable (fun σ : ℕ → Spin V => fun i => σ (e i)) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))

private lemma measurable_sign_bool : Measurable (sign : Bool → ℝ) :=
  measurable_of_countable _

private lemma measurable_profileArray_aux {V : Type} [Fintype V] (C : Parisi.Local.Radius)
    (w : V → ℝ) :
    Measurable (profileArray C w) := by
  unfold profileArray
  refine measurable_pi_iff.mpr (fun a => measurable_pi_iff.mpr (fun b => ?_))
  have hw : Measurable (fun σ : ℕ → Spin V => weighted w σ a b) := by
    unfold weighted u
    refine Finset.measurable_sum _ (fun x _ => ?_)
    exact (measurable_const.mul
      ((measurable_sign_bool.comp ((measurable_pi_apply x).comp (measurable_pi_apply a))).mul
        (measurable_sign_bool.comp ((measurable_pi_apply x).comp (measurable_pi_apply b)))))
  unfold Parisi.Local.clip
  exact (continuous_projIcc.measurable).comp hw

private lemma profileArray_comp_reindex {V : Type} [Fintype V] (C : Parisi.Local.Radius)
    (w : V → ℝ) (e : Equiv.Perm ℕ) :
    (fun R : Overlaps C.val => fun i j => R (e i) (e j)) ∘ profileArray C w =
      profileArray C w ∘ (fun σ : ℕ → Spin V => fun i => σ (e i)) :=
  rfl

public theorem profileArrayPerm : Parisi.profileArrayPermStatement := by
  intro V _ C P w _hcont hmap hperm e
  apply ProbabilityMeasure.toMeasure_injective
  have hg : Measurable (profileArray C w) := measurable_profileArray_aux C w
  have hρ : Measurable (fun σ : ℕ → Spin V => fun i => σ (e i)) :=
    measurable_reindex_sample e
  have hF : Measurable (fun R : Overlaps C.val => fun i j => R (e i) (e j)) :=
    measurable_reindex_overlaps C.val e
  rw [ProbabilityMeasure.toMeasure_map, hmap, Measure.map_map hF hg,
    profileArray_comp_reindex C w e, ← Measure.map_map hg hρ, hperm e]

end Parisi.Profile.Proofs
