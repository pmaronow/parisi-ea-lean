module
public import Parisi.AuxKernel.Statements.Forest

namespace Parisi.AuxKernel.Proofs

private theorem akSlot_injective_aux (r : ℕ) :
    Function.Injective (Parisi.akSlot (r := r)) := by
  rintro ⟨a, b, i, β⟩ ⟨a', b', i', β'⟩ h
  dsimp only [Parisi.akSlot] at h
  obtain ⟨hi, hβ⟩ := Sigma.mk.inj h
  subst hi
  have h2 := eq_of_heq hβ
  have h3 : Nat.pair a b = Nat.pair a' b' := by
    have := congrArg (fun f : Fin (i.val + 1) → ℕ => f 0) h2
    simpa only [Fin.cons_zero] using this
  have h4 : β = β' := by
    have := congrArg Fin.tail h2
    simpa only [Fin.tail_cons] using this
  obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp h3
  subst ha hb h4
  rfl

public theorem AKSlot : Parisi.AKSlotStatement := by
  intro r
  exact akSlot_injective_aux r

end Parisi.AuxKernel.Proofs
