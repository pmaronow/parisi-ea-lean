module
public import Parisi.TorusProfile.Statements.Disorder

namespace Parisi.TorusProfile.Proofs

public theorem tpSelectInj : Parisi.tpSelectInjStatement := by
  intro d L b hb p q hpq
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  cases i with
  | none =>
    cases j with
    | none =>
      have hxy : x = y := Sum.inl_injective hpq
      subst hxy
      rfl
    | some j =>
      exact absurd hpq (Sum.inl_ne_inr)
  | some i =>
    cases j with
    | none =>
      exact absurd hpq (Sum.inr_ne_inl)
    | some j =>
      have h1 : b (x, i) = b (y, j) := Sum.inr_injective hpq
      have h2 : (x, i) = (y, j) := hb h1
      obtain ⟨hxy, hij⟩ := Prod.mk.inj h2
      subst hxy
      subst hij
      rfl

end Parisi.TorusProfile.Proofs
