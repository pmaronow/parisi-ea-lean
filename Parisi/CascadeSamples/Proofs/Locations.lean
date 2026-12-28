module
public import Parisi.CascadeSamples.Statements.Forest

namespace Parisi.CascadeSamples.Proofs

open Parisi.CascadeSamples Parisi.Cascade

private theorem root_ne_child_fst (r k l : ℕ) (i : Fin r) (x : Branches i.val) :
    (location r none).1 ≠ (location r (some (k, l, ⟨i, x⟩))).1 := by
  intro h
  have h' : (0 : ℕ) = i.val + 1 := congrArg Fin.val h
  omega

private theorem location_injective (r : ℕ) : Function.Injective (location r) := by
  rintro (_ | ⟨k, l, ⟨i, x⟩⟩) (_ | ⟨k', l', ⟨i', x'⟩⟩) h
  · rfl
  · exact absurd (congrArg Sigma.fst h) (root_ne_child_fst r k' l' i' x')
  · exact absurd (congrArg Sigma.fst h).symm (root_ne_child_fst r k l i x)
  · have hi : i.succ = i'.succ := congrArg Sigma.fst h
    have hi' : i = i' := Fin.succ_injective _ hi
    subst hi'
    have h2 := Sigma.mk.inj_iff.mp h
    have h3 := eq_of_heq h2.2
    have hc := congrFun h3 0
    simp only [Fin.cons_zero] at hc
    have hx := congrArg Fin.tail h3
    simp only [Fin.tail_cons] at hx
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hc
    subst hx
    rfl

public theorem Locations : Parisi.CascadeSamples.LocationsStatement := by
  intro r
  exact location_injective r

end Parisi.CascadeSamples.Proofs
