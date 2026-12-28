module
public import Parisi.GramUniqueness.Statements.Recovery

namespace Parisi.GramUniqueness.Proofs

private theorem fst_lt_bound (s : Finset (ℕ × ℕ)) (a : s) :
    a.val.1 < s.sup (fun p : ℕ × ℕ => max p.1 p.2) + 1 := by
  have h : max a.val.1 a.val.2 ≤ s.sup (fun p : ℕ × ℕ => max p.1 p.2) :=
    Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) a.property
  exact Nat.lt_succ_of_le (le_trans (le_max_left _ _) h)

private theorem snd_lt_bound (s : Finset (ℕ × ℕ)) (a : s) :
    a.val.2 < s.sup (fun p : ℕ × ℕ => max p.1 p.2) + 1 := by
  have h : max a.val.1 a.val.2 ≤ s.sup (fun p : ℕ × ℕ => max p.1 p.2) :=
    Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) a.property
  exact Nat.lt_succ_of_le (le_trans (le_max_right _ _) h)

private theorem measurable_extract {n : ℕ} (s : Finset (ℕ × ℕ))
    (i j : s → Fin n) :
    Measurable (fun (b : Parisi.Block 1 n) (a : s) => b (i a) (j a)) := by
  apply Measurable.of_eval
  intro a
  exact (measurable_pi_apply (j a)).comp (measurable_pi_apply (i a))

public theorem CoordinateFactor : Parisi.GramUniqueness.CoordinateFactorStatement := by
  unfold Parisi.GramUniqueness.CoordinateFactorStatement
  intro s
  refine ⟨s.sup (fun p : ℕ × ℕ => max p.1 p.2) + 1,
    fun b a => b ⟨a.val.1, fst_lt_bound s a⟩ ⟨a.val.2, snd_lt_bound s a⟩, ?_, ?_⟩
  · exact measurable_extract s
      (fun a => ⟨a.val.1, fst_lt_bound s a⟩) (fun a => ⟨a.val.2, snd_lt_bound s a⟩)
  · funext R a
    rfl

end Parisi.GramUniqueness.Proofs
