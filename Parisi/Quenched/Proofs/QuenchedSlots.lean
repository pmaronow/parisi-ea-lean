module
public import Parisi.Quenched.Statements.Replica

namespace Parisi.Quenched.Proofs

private theorem slot_small (n : ℕ) (i : Fin n) (s : ℕ) (hs : s < 2) :
    quenchedSlot n (i, s) = 2 * i.val + s := by
  unfold quenchedSlot
  simp [hs]

private theorem slot_tail (n : ℕ) (i : Fin n) (s : ℕ) (hs : ¬ s < 2) :
    quenchedSlot n (i, s) = 2 * n + Nat.pair i.val s := by
  unfold quenchedSlot
  simp [hs]

public theorem QuenchedSlots : Parisi.QuenchedSlotsStatement := by
  unfold QuenchedSlotsStatement
  intro n p q hpq
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases hs : s < 2 <;> by_cases ht : t < 2
  ·
    rw [slot_small n i s hs, slot_small n j t ht] at hpq
    have hi : i = j := Fin.ext (by omega)
    have hst : s = t := by omega
    subst hi
    subst hst
    rfl
  ·
    rw [slot_small n i s hs, slot_tail n j t ht] at hpq
    omega
  ·
    rw [slot_tail n i s hs, slot_small n j t ht] at hpq
    omega
  ·
    rw [slot_tail n i s hs, slot_tail n j t ht] at hpq
    have hp : Nat.pair i.val s = Nat.pair j.val t := by omega
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
    have hi : i = j := Fin.ext h1
    subst hi
    subst h2
    rfl

end Parisi.Quenched.Proofs
