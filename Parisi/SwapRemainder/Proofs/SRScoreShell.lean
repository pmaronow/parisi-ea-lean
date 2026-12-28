module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private lemma unit_step {L : Parisi.Side} (u v : ZMod L.val)
    (h : min (u - v).val (v - u).val = 1) :
    v = u + 1 ∨ v = u - 1 := by
  have hlt : 1 < L.val := by
    have := L.property
    omega
  rcases (show (u - v).val = 1 ∨ (v - u).val = 1 by omega) with h1 | h1
  · right
    have h2 : u - v = 1 := (ZMod.val_eq_one hlt _).1 h1
    linear_combination -h2
  · left
    have h2 : v - u = 1 := (ZMod.val_eq_one hlt _).1 h1
    linear_combination h2

private lemma zero_step {L : Parisi.Side} (u v : ZMod L.val)
    (h : min (u - v).val (v - u).val = 0) : v = u := by
  rcases (show (u - v).val = 0 ∨ (v - u).val = 0 by omega) with h1 | h1
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h1)).symm
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h1)

public theorem SRScoreShell : Parisi.SRScoreShellStatement := by
  unfold Parisi.SRScoreShellStatement
  intro d L x y h
  have hsum : ∑ j, min (x j - y j).val (y j - x j).val = 1 := h
  have hne : ∑ j, min (x j - y j).val (y j - x j).val ≠ 0 := by
    rw [hsum]
    exact one_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hi' : min (x i - y i).val (y i - x i).val ≠ 0 := hi
  have hrest : min (x i - y i).val (y i - x i).val +
      ∑ j ∈ Finset.univ.erase i, min (x j - y j).val (y j - x j).val = 1 :=
    (Finset.add_sum_erase Finset.univ (fun j => min (x j - y j).val (y j - x j).val)
      (Finset.mem_univ i)).trans hsum
  have hi1 : min (x i - y i).val (y i - x i).val = 1 := by omega
  have hz : ∑ j ∈ Finset.univ.erase i, min (x j - y j).val (y j - x j).val = 0 := by
    omega
  have hj : ∀ j, j ≠ i → y j = x j := by
    intro j hji
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
    exact zero_step (x j) (y j) ((Finset.sum_eq_zero_iff.1 hz) j hmem)
  have hy : y = x + (Parisi.axis i : Parisi.Torus d L) ∨
      y = x - (Parisi.axis i : Parisi.Torus d L) := by
    rcases unit_step (x i) (y i) hi1 with hyi | hyi
    · left
      funext j
      by_cases hji : j = i
      · subst hji
        simp [Parisi.axis, hyi]
      · rw [hj j hji]
        simp [Parisi.axis, hji]
    · right
      funext j
      by_cases hji : j = i
      · subst hji
        simp [Parisi.axis, hyi]
      · rw [hj j hji]
        simp [Parisi.axis, hji]
  rcases hy with hy | hy
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hy.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hy.symm⟩)

end Parisi.SwapRemainder.Proofs
