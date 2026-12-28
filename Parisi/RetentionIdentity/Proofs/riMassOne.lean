module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

open Parisi.Local

private theorem riMassOne_group (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) :
    ∑ s : Finset V, bernoulliMass a s =
      ∑ m ∈ Finset.range (Fintype.card V + 1),
        (Fintype.card V).choose m • (a ^ m * (1 - a) ^ (Fintype.card V - m)) := by
  calc ∑ s : Finset V, bernoulliMass a s
      = ∑ s ∈ (Finset.univ : Finset V).powerset,
          (fun m : ℕ => a ^ m * (1 - a) ^ (Fintype.card V - m)) s.card := by
        rw [Finset.powerset_univ]
        exact Finset.sum_congr rfl fun s _ => rfl
    _ = ∑ m ∈ Finset.range (Fintype.card V + 1),
          (Fintype.card V).choose m • (a ^ m * (1 - a) ^ (Fintype.card V - m)) := by
        have h := Finset.sum_powerset_apply_card (α := ℝ) (β := V)
          (fun m : ℕ => a ^ m * (1 - a) ^ (Fintype.card V - m))
          (x := (Finset.univ : Finset V))
        rw [Finset.card_univ] at h
        exact h

private theorem riMassOne_binomial (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) :
    ∑ s : Finset V, bernoulliMass a s = 1 := by
  rw [riMassOne_group V a]
  have h := add_pow a (1 - a) (Fintype.card V)
  have h1 : a + (1 - a) = 1 := by ring
  rw [h1, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h.symm
  simp only [nsmul_eq_mul]
  ring

public theorem riMassOne : Parisi.riMassOneStatement := by
  intro V _ _ a
  exact riMassOne_binomial V a

end Parisi.RetentionIdentity.Proofs
