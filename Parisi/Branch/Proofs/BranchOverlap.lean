module
public import Parisi.Branch.Statements.Site

namespace Parisi.Branch.Proofs

private lemma abs_sign_eq (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma abs_weighted_le {V : Type} [Fintype V] (w : V → ℝ) (hw : ∀ k, 0 ≤ w k)
    (C : ℝ) (hC : ∑ k, w k ≤ C) (σ : ℕ → Parisi.Spin V) (i j : ℕ) :
    |Parisi.weighted w σ i j| ≤ C := by
  unfold Parisi.weighted Parisi.u
  calc |∑ k, w k * (Parisi.sign (σ i k) * Parisi.sign (σ j k))|
      ≤ ∑ k, |w k * (Parisi.sign (σ i k) * Parisi.sign (σ j k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, w k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul, abs_mul, abs_sign_eq, abs_sign_eq, abs_of_nonneg (hw k)]
        ring
    _ ≤ C := hC

private lemma sum_outside_le {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (i : V)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ j : {j : V // j ≠ i}, f j.val ≤ ∑ j, f j := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun j : V => j ≠ i) f
  have h2 : 0 ≤ ∑ j : {j : V // ¬ (j ≠ i)}, f j.val :=
    Finset.sum_nonneg (fun j _ => hf j.val)
  linarith

public theorem BranchOverlap : Parisi.BranchOverlapStatement := by
  intro n x hF
  refine ⟨?_, ?_⟩
  · intro σ
    exact hF _ (fun j => abs_weighted_le (x.D.K x.i) (fun k => x.D.valid.2.1 x.i k)
      (x.d.C.val) (x.rows x.i) σ _ _)
  · intro τ
    exact hF _ (fun j => abs_weighted_le
      (fun k : {k : x.D.V // k ≠ x.i} => x.D.K x.i k.val)
      (fun k => x.D.valid.2.1 x.i k.val)
      (x.d.C.val)
      ((sum_outside_le (x.D.K x.i) x.i (fun y => x.D.valid.2.1 x.i y)).trans (x.rows x.i))
      τ _ _)

end Parisi.Branch.Proofs
