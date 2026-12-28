module
public import Parisi.GuerraFinite.Statements.Covariance

namespace Parisi.GuerraFinite.Proofs

private lemma child_eq_iff_prefix {r : ℕ} (α β : Parisi.Cascade.Branches r) (i : Fin r) :
    Parisi.Cascade.child α i = Parisi.Cascade.child β i ↔
      ∀ j : Fin r, j.val ≤ i.val → α j = β j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j.val, Nat.lt_succ_of_le hj⟩
  · intro h
    funext j
    exact h ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩ (Nat.le_of_lt_succ j.isLt)

private lemma exists_cut {r : ℕ} (α β : Parisi.Cascade.Branches r) :
    ∃ m : ℕ, m ≤ r ∧
      (∀ (n : ℕ) (hn : n < r), n < m → α ⟨n, hn⟩ = β ⟨n, hn⟩) ∧
      (∀ hm : m < r, α ⟨m, hm⟩ ≠ β ⟨m, hm⟩) := by
  classical
  by_cases hD : ∃ n : ℕ, ∃ hn : n < r, α ⟨n, hn⟩ ≠ β ⟨n, hn⟩
  · refine ⟨Nat.find (p := fun n : ℕ => ∃ hn : n < r, α ⟨n, hn⟩ ≠ β ⟨n, hn⟩) hD,
      ?_, ?_, ?_⟩
    · obtain ⟨hn, _⟩ := Nat.find_spec hD
      exact hn.le
    · intro n hn hnm
      by_contra hc
      exact Nat.find_min hD hnm ⟨hn, hc⟩
    · intro hm
      obtain ⟨_, hne⟩ := Nat.find_spec hD
      exact hne
  · refine ⟨r, le_rfl, ?_, ?_⟩
    · intro n hn _
      by_contra hc
      exact hD ⟨n, hn, hc⟩
    · intro hm
      exact absurd hm (lt_irrefl r)

public theorem GFChildBlock : Parisi.GFChildBlockStatement := by
  unfold Parisi.GFChildBlockStatement
  intro r α β
  obtain ⟨m, hle, hpre, hdiff⟩ := exists_cut α β
  refine ⟨⟨m, Nat.lt_succ_of_le hle⟩, ?_⟩
  intro i
  have hk : (⟨m, Nat.lt_succ_of_le hle⟩ : Fin (r + 1)).val = m := rfl
  rw [hk, child_eq_iff_prefix]
  constructor
  · intro h
    by_contra hc
    have hc' : m ≤ i.val := not_lt.mp hc
    have hmr : m < r := lt_of_le_of_lt hc' i.isLt
    exact hdiff hmr (h ⟨m, hmr⟩ hc')
  · intro hi j hj
    exact hpre j.val j.isLt (lt_of_le_of_lt hj hi)

end Parisi.GuerraFinite.Proofs
