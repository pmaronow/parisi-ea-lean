module
public import Parisi.RetentionIdentity.Statements.Bounds

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem riDrop_cavity_valid {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (hK : ValidProfile K) (i : V) :
    ValidProfile (cavityProfile K i) :=
  ⟨fun x y => hK.1 x.val y.val, fun x y => hK.2.1 x.val y.val, fun x => hK.2.2 x.val⟩

private theorem riDrop_card {V : Type} [Fintype V] [DecidableEq V] (i : V) :
    Fintype.card {j : V // j ≠ i} + 1 = Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun x : V => x = i)
  rw [Fintype.card_subtype_eq] at h
  have h' : Fintype.card {j : V // j ≠ i} = Fintype.card V - 1 := h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

private theorem riDrop_row_split {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (j : {j : V // j ≠ i}) :
    row K j.1 = K j.1 i + row (cavityProfile K i) j := by
  show ∑ k, K j.1 k = K j.1 i + ∑ k : {k : V // k ≠ i}, K j.1 k.1
  exact Fintype.sum_eq_add_sum_subtype_ne (fun k => K j.1 k) i

private theorem riDrop_column {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (hK : ValidProfile K) (i : V) :
    ∑ j : {j : V // j ≠ i}, K j.1 i = row K i := by
  have h1 : ∑ j, K j i = K i i + ∑ j : {j : V // j ≠ i}, K j.1 i :=
    Fintype.sum_eq_add_sum_subtype_ne (fun j => K j i) i
  have h2 : ∑ j, K j i = row K i := by
    unfold row
    exact Finset.sum_congr rfl fun j _ => hK.1 j i
  have h3 : K i i = 0 := hK.2.2 i
  linarith

private theorem riDrop_sum {V : Type} [Fintype V] [DecidableEq V]
    (K : Profile V) (hK : ValidProfile K) (i : V) :
    ∑ j, row K j = ∑ j : {j : V // j ≠ i}, row (cavityProfile K i) j + 2 * row K i := by
  have hsum : ∑ j, row K j = row K i + ∑ j : {j : V // j ≠ i}, row K j.1 :=
    Fintype.sum_eq_add_sum_subtype_ne (row K) i
  have hs2 : ∑ j : {j : V // j ≠ i}, row K j.1
      = ∑ j : {j : V // j ≠ i}, (K j.1 i + row (cavityProfile K i) j) :=
    Finset.sum_congr rfl fun j _ => riDrop_row_split K i j
  rw [hsum, hs2, Finset.sum_add_distrib, riDrop_column K hK i]
  ring

public theorem riDrop : Parisi.riDropStatement := by
  unfold Parisi.riDropStatement
  intro V _ _ K hK i
  exact ⟨riDrop_cavity_valid K hK i, riDrop_card i, riDrop_sum K hK i⟩

end Parisi.RetentionIdentity.Proofs
