module
public import Parisi.Regression.Statements.Tests

namespace Parisi.Regression.Proofs

private lemma abs_sign_le_one (b : Bool) : |Parisi.sign b| ≤ 1 := by
  cases b <;> norm_num [Parisi.sign]

private lemma abs_u_le_one {W : Type} (σ : ℕ → Parisi.Spin W) (i j : ℕ) (x : W) :
    |Parisi.u σ i j x| ≤ 1 := by
  unfold Parisi.u
  rw [abs_mul]
  have h1 := abs_sign_le_one (σ i x)
  have h2 := abs_sign_le_one (σ j x)
  nlinarith [abs_nonneg (Parisi.sign (σ i x)), abs_nonneg (Parisi.sign (σ j x))]

private lemma abs_weighted_le {W : Type} [Fintype W] (w : W → ℝ) (hw : ∀ x, 0 ≤ w x)
    (σ : ℕ → Parisi.Spin W) (i j : ℕ) :
    |Parisi.weighted w σ i j| ≤ ∑ x, w x := by
  unfold Parisi.weighted
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw x)]
  have h := abs_u_le_one σ i j x
  nlinarith [hw x]

private lemma sum_outside_le {V : Type} [Fintype V] [DecidableEq V] (K : Parisi.Profile V)
    (i : V) (hK : ∀ x y, 0 ≤ K x y) :
    ∑ x : {j : V // j ≠ i}, K i x.val ≤ Parisi.Local.row K i := by
  have key : ∑ j ∈ Finset.univ.erase i, K i j = ∑ x : {j : V // j ≠ i}, K i x.val :=
    Finset.sum_subtype _ (fun x => by simp) _
  unfold Parisi.Local.row
  rw [← key]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => hK i j)

private lemma regRange_holds (C : Parisi.Local.Radius) (s : Parisi.RegSite C) :
    Parisi.regRange s := by
  have hrow : Parisi.Local.row s.D.K s.i ≤ C.val := s.bound s.i
  have hnn : ∀ x y, 0 ≤ s.D.K x y := s.D.valid.2.1
  unfold Parisi.regRange
  refine ⟨fun τ a b => ?_, fun τ a b => ?_⟩
  · refine (abs_weighted_le (s.D.K s.i) (fun x => hnn s.i x) τ a b).trans ?_
    exact hrow
  · refine (abs_weighted_le (Parisi.regK s) (fun x => hnn s.i x.val) τ a b).trans ?_
    exact (sum_outside_le s.D.K s.i hnn).trans hrow

public theorem RegRange : Parisi.RegRangeStatement := by
  unfold Parisi.RegRangeStatement
  intro C s
  exact regRange_holds C s

end Parisi.Regression.Proofs
