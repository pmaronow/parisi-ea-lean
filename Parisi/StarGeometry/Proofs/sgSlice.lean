module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

open Parisi Parisi.Spatial

private lemma sign_mul_self_eq_one (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

private lemma one_add_sign_mul_eq_zero {a b : Bool} (h : a ≠ b) :
    1 + sign a * sign b = 0 := by
  cases a <;> cases b <;> simp_all [sign]

private lemma character_mul_character_eq_prod {d : Dim} {L : Side}
    (A : Finset (Torus d L)) (s t : Spin (Torus d L)) :
    character A s * character A t = ∏ z ∈ A, (sign (s z) * sign (t z)) := by
  unfold character
  rw [Finset.prod_mul_distrib]

public theorem sgSlice : Parisi.sgSliceStatement := by
  intro d L W s t
  rw [Finset.sum_congr rfl (fun A _ => character_mul_character_eq_prod A s t)]
  rw [← Finset.prod_one_add (f := fun z => sign (s z) * sign (t z)) W]
  split_ifs with h
  · have hfac : ∀ z ∈ W, (1 + sign (s z) * sign (t z)) = 2 := by
      intro z hz
      rw [h z hz, sign_mul_self_eq_one]
      norm_num
    rw [Finset.prod_congr rfl hfac, Finset.prod_const]
  · have hex : ∃ z ∈ W, s z ≠ t z := by
      by_contra hc
      exact h (fun z hz => by_contra fun hne => hc ⟨z, hz, hne⟩)
    obtain ⟨z, hz, hne⟩ := hex
    exact Finset.prod_eq_zero (f := fun z => 1 + sign (s z) * sign (t z)) hz
      (one_add_sign_mul_eq_zero hne)

end Parisi.StarGeometry.Proofs
