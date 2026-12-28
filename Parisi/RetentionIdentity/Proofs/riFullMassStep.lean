module
public import Parisi.RetentionIdentity.Statements.Endpoints

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem riFullMass_bernoulli_of_ne_univ (V : Type) [Fintype V] [DecidableEq V]
    (s : Finset V) (hs : s ≠ Finset.univ) : bernoulliMass 1 s = 0 := by
  have hlt : s.card < Fintype.card V :=
    (Finset.card_lt_iff_ne_univ s).mpr hs
  have hpos : Fintype.card V - s.card ≠ 0 :=
    (Nat.sub_pos_of_lt hlt).ne'
  unfold bernoulliMass
  rw [sub_self, zero_pow hpos, mul_zero]

private theorem riFullMass_bernoulli_univ (V : Type) [Fintype V] [DecidableEq V] :
    bernoulliMass 1 (Finset.univ : Finset V) = 1 := by
  simp [bernoulliMass]

private theorem riFullMass_step (V : Type) [Fintype V] [DecidableEq V] (p : Parameters)
    (K : Profile V) (hfull : riFullStatement) :
    scaledPressure p K 1 = pressure p K := by
  unfold scaledPressure pressure
  congr 1
  rw [Finset.sum_eq_single (Finset.univ : Finset V)]
  · rw [riFullMass_bernoulli_univ V, one_mul]
    have h := hfull p V K
    unfold riD at h
    exact h
  · intro s _ hs
    rw [riFullMass_bernoulli_of_ne_univ V s hs, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

public theorem riFullMassStep : Parisi.riFullMassStepStatement := by
  intro hfull p V _ _ _ K
  exact riFullMass_step V p K hfull

end Parisi.RetentionIdentity.Proofs
