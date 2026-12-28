module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open Parisi Parisi.Local

section Columns

variable {V : Type}

private theorem col_vertex (i : V) (x : Outside i) :
    Parisi.sensColumns i (Sum.inl (Sum.inl x)) = Sum.inl x.val := rfl

private theorem col_edge (i : V) (e : Edge (Outside i)) :
    Parisi.sensColumns i (Sum.inl (Sum.inr e)) = Sum.inr ⟨e.val.map Subtype.val,
      fun h => e.property ((Sym2.isDiag_map Subtype.val_injective).mp h)⟩ := rfl

private theorem col_incident (i : V) (x : Outside i) :
    Parisi.sensColumns i (Sum.inr x) = Sum.inr ⟨s(i, x.val),
      fun h => x.property (Sym2.mk_isDiag_iff.mp h).symm⟩ := rfl

private theorem map_ne_incident (i : V) (e : Sym2 (Outside i)) (y : Outside i) :
    e.map Subtype.val ≠ s(i, y.val) := by
  refine Sym2.ind (fun a b => ?_) e
  intro h
  rw [Sym2.map_mk] at h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact a.property h1
  · exact b.property h2

private theorem edge_outside (i a b : V) (ha : a ≠ i) (hb : b ≠ i)
    (he : ¬ (s(a, b) : Sym2 V).IsDiag) :
    Parisi.sensColumns i (Sum.inl (Sum.inr
      ⟨s((⟨a, ha⟩ : Outside i), (⟨b, hb⟩ : Outside i)),
        fun h => he (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h)))⟩)) =
      Sum.inr ⟨s(a, b), he⟩ := rfl

private theorem edge_surj (i : V) (e : Sym2 V) : ∀ he : ¬ e.IsDiag,
    ∃ c : Features (Outside i) ⊕ Outside i, Parisi.sensColumns i c = Sum.inr ⟨e, he⟩ := by
  refine Sym2.ind (fun a b => ?_) e
  intro he
  have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
  by_cases ha : a = i
  · refine ⟨Sum.inr ⟨b, fun hb => hab (ha.trans hb.symm)⟩, ?_⟩
    rw [col_incident]
    congr 1
    exact Subtype.ext (by show s(i, b) = s(a, b); rw [ha])
  · by_cases hb : b = i
    · refine ⟨Sum.inr ⟨a, ha⟩, ?_⟩
      rw [col_incident]
      congr 1
      exact Subtype.ext (by show s(i, a) = s(a, b); rw [hb]; exact Sym2.eq_swap)
    · exact ⟨_, edge_outside i a b ha hb he⟩

private theorem columns_injective (i : V) : Function.Injective (Parisi.sensColumns i) := by
  rintro ((x | e) | x) ((y | f) | y) h
  · rw [col_vertex, col_vertex] at h
    rw [Subtype.ext (Sum.inl_injective h)]
  · rw [col_vertex, col_edge] at h
    cases h
  · rw [col_vertex, col_incident] at h
    cases h
  · rw [col_edge, col_vertex] at h
    cases h
  · rw [col_edge, col_edge] at h
    have h2 : e.val.map Subtype.val = f.val.map Subtype.val :=
      congrArg Subtype.val (Sum.inr.inj h)
    rw [Subtype.ext (Sym2.map.injective Subtype.val_injective h2)]
  · rw [col_edge, col_incident] at h
    have h2 : e.val.map Subtype.val = s(i, y.val) := congrArg Subtype.val (Sum.inr.inj h)
    exact absurd h2 (map_ne_incident i e.val y)
  · rw [col_incident, col_vertex] at h
    cases h
  · rw [col_incident, col_edge] at h
    have h2 : s(i, x.val) = f.val.map Subtype.val := congrArg Subtype.val (Sum.inr.inj h)
    exact absurd h2.symm (map_ne_incident i f.val x)
  · rw [col_incident, col_incident] at h
    have h2 : s(i, x.val) = s(i, y.val) := congrArg Subtype.val (Sum.inr.inj h)
    rw [Subtype.ext (Sym2.congr_right.mp h2)]

private theorem range_iff (i : V) (j : Features V) :
    j ∈ Set.range (Parisi.sensColumns i) ↔ j ≠ Sum.inl i := by
  constructor
  · rintro ⟨c, rfl⟩ h
    rcases c with (x | e) | x
    · rw [col_vertex] at h
      exact x.property (Sum.inl_injective h)
    · rw [col_edge] at h
      cases h
    · rw [col_incident] at h
      cases h
  · intro h
    rcases j with v | ⟨e, he⟩
    · exact ⟨Sum.inl (Sum.inl ⟨v, fun hv => h (congrArg Sum.inl hv)⟩),
        col_vertex i ⟨v, fun hv => h (congrArg Sum.inl hv)⟩⟩
    · obtain ⟨c, hc⟩ := edge_surj i e he
      exact ⟨c, hc⟩

end Columns

public theorem SensColumns : Parisi.SensColumnsStatement := by
  intro V i
  exact ⟨columns_injective i, fun j => range_iff i j⟩

end Parisi.Sensitivity.Proofs
