module
public import Parisi.Factor.Statements.Width

namespace Parisi.Factor.Proofs

open Parisi

private lemma faRowSlice_sqNorm {n : ℕ} {V : Type} [Fintype V] (K : Parisi.Profile V)
    (m : Parisi.Local.Pairs n) (i : V) :
    Parisi.Local.sqNorm (Parisi.faRowVector K (m, i)) = Parisi.Local.rowSq K i := by
  unfold Parisi.Local.sqNorm Parisi.Local.rowSq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
  · simp [Parisi.faRowVector]
  · intro p _ hp
    simp [Parisi.faRowVector, hp]
  · intro h
    exact absurd (Finset.mem_univ m) h

private lemma faRowSlice_lin {n : ℕ} {V : Type} [Fintype V] (K : Parisi.Profile V)
    (m : Parisi.Local.Pairs n) (i : V) (g : Parisi.Local.Pairs n × V → ℝ) :
    Parisi.Local.lin (Parisi.faRowVector K (m, i)) g = ∑ j, K i j * g (m, j) := by
  unfold Parisi.Local.lin
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
  · simp [Parisi.faRowVector]
  · intro p _ hp
    simp [Parisi.faRowVector, hp]
  · intro h
    exact absurd (Finset.mem_univ m) h

public theorem faRowSlice : Parisi.faRowSliceStatement := by
  intro V _ n K r
  obtain ⟨m, i⟩ := r
  exact ⟨faRowSlice_sqNorm K m i, fun g => faRowSlice_lin K m i g⟩

end Parisi.Factor.Proofs
