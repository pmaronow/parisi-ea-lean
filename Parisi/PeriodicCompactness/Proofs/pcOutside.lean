module
public import Parisi.PeriodicCompactness.Statements.Lift

namespace Parisi.PeriodicCompactness.Proofs

private theorem coord_eq_pm_one_of_min {n : ℕ} [NeZero n] (a : ZMod n)
    (h : min (-a).val a.val = 1) : a = 1 ∨ a = -1 := by
  rcases min_choice (-a).val a.val with h' | h'
  · rw [h] at h'
    right
    have h1 : -a = 1 := by
      rw [← ZMod.natCast_zmod_val (-a), ← h']
      simp
    simpa using congrArg Neg.neg h1
  · rw [h] at h'
    left
    rw [← ZMod.natCast_zmod_val a, ← h']
    simp

private theorem coord_eq_zero_of_min {n : ℕ} [NeZero n] (a : ZMod n)
    (h : min (-a).val a.val = 0) : a = 0 := by
  rcases min_choice (-a).val a.val with h' | h'
  · rw [h] at h'
    have h1 : -a = 0 := (ZMod.val_eq_zero (-a)).mp h'.symm
    simpa using h1
  · rw [h] at h'
    exact (ZMod.val_eq_zero a).mp h'.symm

private theorem torusDist_zero_eq {d : Dim} {L : Side} (w : Torus d L)
    (h : torusDist 0 w = 1) : ∃ i : Axis d, w = axis i ∨ w = -axis i := by
  unfold torusDist at h
  simp only [Pi.zero_apply, zero_sub, sub_zero] at h
  have hne : ∑ i, min (-w i).val (w i).val ≠ 0 := by
    rw [h]
    exact one_ne_zero
  obtain ⟨i, -, hfi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hfi' : min (-w i).val (w i).val ≠ 0 := hfi
  have hsplit : min (-w i).val (w i).val +
      ∑ j ∈ Finset.univ.erase i, min (-w j).val (w j).val = 1 :=
    (Finset.add_sum_erase Finset.univ (fun j => min (-w j).val (w j).val)
      (Finset.mem_univ i)).trans h
  have h1 : min (-w i).val (w i).val = 1 := by omega
  have hB : ∑ j ∈ Finset.univ.erase i, min (-w j).val (w j).val = 0 := by omega
  have hrest := Finset.sum_eq_zero_iff.mp hB
  have hzero : ∀ j, j ≠ i → w j = 0 := fun j hj =>
    coord_eq_zero_of_min (w j) (hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  refine ⟨i, ?_⟩
  rcases coord_eq_pm_one_of_min (w i) h1 with hp | hm
  · left
    funext j
    by_cases hj : j = i
    · subst hj
      simp [axis, hp]
    · simp [axis, hj, hzero j hj]
  · right
    funext j
    by_cases hj : j = i
    · subst hj
      simp [axis, hm]
    · simp [axis, hj, hzero j hj]

public theorem pcOutside : Parisi.pcOutsideStatement := by
  unfold Parisi.pcOutsideStatement
  intro _ d L e he
  have hmk : Sym2.mk e.val.out.1 e.val.out.2 = e.val := Quot.out_eq e.val
  have key : ∀ x y : Torus d L, Sym2.mk x y = e.val → torusDist 0 (y - x) = 1 → False := by
    intro x y hxy hd
    obtain ⟨i, hw | hw⟩ := torusDist_zero_eq (y - x) hd
    · have hy : y = x + axis i := by
        rw [← hw]
        abel
      have hmem : Sym2.mk x (x + axis i) = e.val := by
        rw [← hxy, hy]
      exact he (Set.mem_range.mpr ⟨(x, i), hmem⟩)
    · have hneg : axis i = -(y - x) := by
        rw [hw, neg_neg]
      have hx : x = y + axis i := by
        rw [hneg]
        abel
      have hmem : Sym2.mk y (y + axis i) = e.val := by
        rw [← hx, ← hxy, Sym2.eq_swap]
      exact he (Set.mem_range.mpr ⟨(y, i), hmem⟩)
  dsimp only [torusK]
  split_ifs with hd
  · exact (key e.val.out.1 e.val.out.2 hmk hd).elim
  · rfl

end Parisi.PeriodicCompactness.Proofs
