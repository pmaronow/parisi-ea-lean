module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

private lemma sign_mul_self_one (s : Bool) : Parisi.sign s * Parisi.sign s = 1 := by
  cases s <;> norm_num [Parisi.sign]

private lemma abs_sign_one (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> norm_num [Parisi.sign]

private lemma abs_u_one {V : Type} (σ : ℕ → Parisi.Spin V) (a b : ℕ) (x : V) :
    |Parisi.u σ a b x| = 1 := by
  unfold Parisi.u
  rw [abs_mul, abs_sign_one, abs_sign_one, one_mul]

private lemma weighted_abs_le {V : Type} [Fintype V] (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (σ : ℕ → Parisi.Spin V) (a b : ℕ) :
    |Parisi.weighted w σ a b| ≤ ∑ x, w x := by
  unfold Parisi.weighted
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [abs_mul, abs_u_one, mul_one, abs_of_nonneg (hw x)]

private lemma weighted_self {V : Type} [Fintype V] (w : V → ℝ) (σ : ℕ → Parisi.Spin V)
    (a : ℕ) : Parisi.weighted w σ a a = ∑ x, w x := by
  unfold Parisi.weighted Parisi.u
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sign_mul_self_one, mul_one]

private lemma clip_eq_of_mem (C : Parisi.Local.Radius) (x : ℝ)
    (hx : x ∈ Set.Icc (-C.val) C.val) : Parisi.Local.clip C x = ⟨x, hx⟩ := by
  unfold Parisi.Local.clip
  exact Set.projIcc_of_mem _ hx

public theorem profileArrayEntries : Parisi.profileArrayEntriesStatement := by
  intro V _ C w hw hC σ a b
  have hle := weighted_abs_le w hw σ a b
  have hC' : |Parisi.weighted w σ a b| ≤ C.val := hle.trans hC
  have hmem : Parisi.weighted w σ a b ∈ Set.Icc (-C.val) C.val := abs_le.mp hC'
  refine ⟨hle, ?_, weighted_self w σ a⟩
  unfold Parisi.profileArray
  rw [clip_eq_of_mem C _ hmem]

end Parisi.Profile.Proofs
