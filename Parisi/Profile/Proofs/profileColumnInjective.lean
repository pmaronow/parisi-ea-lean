module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open Parisi

public theorem profileColumnInjective : Parisi.profileColumnInjectiveStatement := by
  intro V i x y hxy
  rcases x with u | (j | e) | j <;> rcases y with u' | (j' | e') | j' <;>
    simp only [profileColumn, profileKeep, profileBond, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hxy
  all_goals first
    | rfl
    | cases hxy
    | (exfalso; exact j.property hxy)
    | (exfalso; exact j'.property hxy.symm)
    | (obtain rfl := Subtype.ext hxy; rfl)
    | (obtain rfl := Subtype.ext (Sym2.map.injective Subtype.val_injective hxy); rfl)
    | (exfalso
       have hm : i ∈ e.val.map Subtype.val := by
         rw [hxy]; exact Sym2.mem_mk_left _ _
       obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hm
       exact y.property hy)
    | (exfalso
       have hm : i ∈ e'.val.map Subtype.val := by
         rw [← hxy]; exact Sym2.mem_mk_left _ _
       obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hm
       exact y.property hy)
    | (have h := ((Sym2.eq_iff.mp hxy).resolve_right fun h => j'.property h.1.symm).2
       obtain rfl := Subtype.ext h
       rfl)

end Parisi.Profile.Proofs
