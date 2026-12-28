module
public import Parisi.Typical.Statements.Tests

namespace Parisi.Typical.Proofs

private lemma fill_apply_of_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (A : Block 1 n) :
    fill n A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [fill, hi, hj]

private lemma fill_apply_of_not_lt_right {n i j : ℕ} (hi : i < n) (hj : ¬ j < n)
    (A : Block 1 n) : fill n A i j = signed 0 := by
  simp [fill, hi, hj]

private lemma fill_apply_of_not_lt_left {n i j : ℕ} (hi : ¬ i < n) (A : Block 1 n) :
    fill n A i j = signed 0 := by
  simp [fill, hi]

private lemma continuous_fill_apply (n i j : ℕ) :
    Continuous fun A : Block 1 n => fill n A i j := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · have h : (fun A : Block 1 n => fill n A i j) = fun A => A ⟨i, hi⟩ ⟨j, hj⟩ :=
        funext fun A => fill_apply_of_lt hi hj A
      rw [h]
      have h1 : Continuous fun A : Block 1 n => A ⟨i, hi⟩ := continuous_apply _
      have h2 : Continuous fun B : Fin n → Box 1 => B ⟨j, hj⟩ := continuous_apply _
      exact h2.comp h1
    · have h : (fun A : Block 1 n => fill n A i j) = fun _ => signed 0 :=
        funext fun A => fill_apply_of_not_lt_right hi hj A
      rw [h]
      exact continuous_const
  · have h : (fun A : Block 1 n => fill n A i j) = fun _ => signed 0 :=
      funext fun A => fill_apply_of_not_lt_left hi A
    rw [h]
    exact continuous_const

private lemma continuous_fill (n : ℕ) : Continuous (fill n) :=
  continuous_pi fun i => continuous_pi fun j => continuous_fill_apply n i j

private lemma continuous_block (n : ℕ) : Continuous (block (C := 1) n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun R : Arr => R i.val := continuous_apply _
  have h2 : Continuous fun B : ℕ → Box 1 => B j.val := continuous_apply _
  exact h2.comp h1

private lemma fill_block_eventually (R : Arr) (i j : ℕ) :
    ∀ᶠ n in Filter.atTop, fill n (block n R) i j = R i j := by
  filter_upwards [Filter.eventually_gt_atTop (max i j)] with n hn
  have hi : i < n := lt_of_le_of_lt (le_max_left i j) hn
  have hj : j < n := lt_of_le_of_lt (le_max_right i j) hn
  exact fill_apply_of_lt hi hj (block n R)

public theorem TypicalFill : Parisi.TypicalFillStatement := by
  refine ⟨fun n => ⟨continuous_fill n, continuous_block n⟩, fun R => ?_⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hev : (fun n => fill n (block n R) i j) =ᶠ[Filter.atTop] fun _ => R i j := by
    filter_upwards [fill_block_eventually R i j] with n hn
    exact hn
  exact tendsto_const_nhds.congr' hev.symm

end Parisi.Typical.Proofs
