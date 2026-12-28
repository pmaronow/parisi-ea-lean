module
public import Parisi.FourReplicas.Statements.Pivot

namespace Parisi.FourReplicas.Proofs

private lemma swap01_zero : Equiv.swap (0 : ℕ) 1 0 = 1 := Equiv.swap_apply_left 0 1

private lemma swap01_one : Equiv.swap (0 : ℕ) 1 1 = 0 := Equiv.swap_apply_right 0 1

private lemma swap01_two : Equiv.swap (0 : ℕ) 1 2 = 2 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private lemma swap02_zero : Equiv.swap (0 : ℕ) 2 0 = 2 := Equiv.swap_apply_left 0 2

private lemma swap02_one : Equiv.swap (0 : ℕ) 2 1 = 1 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private lemma swap02_two : Equiv.swap (0 : ℕ) 2 2 = 0 := Equiv.swap_apply_right 0 2

public theorem FourSwaps : Parisi.FourSwapsStatement := by
  refine ⟨Equiv.swap (0 : ℕ) 1, Equiv.swap (0 : ℕ) 2, ?_⟩
  intro R hR f
  have hs : ∀ i j, R i j = R j i := hR.1
  constructor
  · change f (R (Equiv.swap (0 : ℕ) 1 0) (Equiv.swap (0 : ℕ) 1 1)) *
      f (R (Equiv.swap (0 : ℕ) 1 0) (Equiv.swap (0 : ℕ) 1 2)) = f (R 1 2) * f (R 0 1)
    rw [swap01_zero, swap01_one, swap01_two, hs 1 0, mul_comm]
  · change f (R (Equiv.swap (0 : ℕ) 2 0) (Equiv.swap (0 : ℕ) 2 1)) *
      f (R (Equiv.swap (0 : ℕ) 2 0) (Equiv.swap (0 : ℕ) 2 2)) = f (R 1 2) * f (R 0 2)
    rw [swap02_zero, swap02_one, swap02_two, hs 2 1, hs 2 0]

end Parisi.FourReplicas.Proofs
