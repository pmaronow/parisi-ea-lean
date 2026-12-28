module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private lemma rep_zero (n R k : ℕ) : Rep (d := d) (L := L) n R k 0 (fun _ _ => 0) := by
  unfold Rep
  refine ⟨⟨0, []⟩, ?_, Nat.zero_le k, ?_, ?_⟩
  · intro t ht
    simp at ht
  · simp [Form.mass]
  · funext σ z
    simp [Form.value]

private lemma rep_add (n R k : ℕ) (a b : ℝ) (G H : Field d L) :
    Rep n R k a G → Rep n R k b H → Rep n R k (a + b) (fun σ z => G σ z + H σ z) := by
  unfold Rep
  rintro ⟨U, hU, hUw, hUm, rfl⟩ ⟨V, hV, hVw, hVm, rfl⟩
  refine ⟨⟨k, U.atoms ++ V.atoms⟩, ?_, le_refl k, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ U.atoms ++ V.atoms := ht
    rcases List.mem_append.mp ht' with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := hU t h
      exact ⟨h1, h2, le_trans h3 hUw, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hV t h
      exact ⟨h1, h2, le_trans h3 hVw, h4⟩
  · unfold Form.mass at hUm hVm ⊢
    simp only [List.map_append, List.sum_append]
    linarith
  · funext σ z
    simp only [Form.value, List.map_append, List.sum_append]

private lemma rep_sum_aux (n R k : ℕ) (a : ℝ) (G : Torus d L → Field d L)
    (H : Finset (Torus d L)) :
    (∀ h ∈ H, Rep n R k a (G h)) → Rep n R k (H.card * a) (fun σ z => ∑ h ∈ H, G h σ z) := by
  classical
  refine Finset.induction_on H ?_ ?_
  · intro _
    simpa using rep_zero (d := d) (L := L) n R k
  · intro x s hx ih hH
    have h1 := rep_add (d := d) (L := L) n R k a ((s.card : ℝ) * a) (G x)
      (fun σ z => ∑ h ∈ s, G h σ z) (hH x (Finset.mem_insert_self x s))
      (ih fun h hh => hH h (Finset.mem_insert_of_mem hh))
    have hval : (fun σ z => ∑ h ∈ insert x s, G h σ z)
        = fun σ z => G x σ z + ∑ h ∈ s, G h σ z := by
      funext σ z
      rw [Finset.sum_insert hx]
    have hcard : ((insert x s).card : ℝ) * a = a + (s.card : ℝ) * a := by
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      ring
    rw [hval, hcard]
    exact h1

public theorem csOffsetSum : Parisi.csOffsetSumStatement := by
  intro d L n R k H a G hG
  exact rep_sum_aux n R k a G H hG

end Parisi.ColumnSwap.Proofs
