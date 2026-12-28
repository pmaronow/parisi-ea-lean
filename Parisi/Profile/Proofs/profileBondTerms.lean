module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open Parisi Parisi.Local

private lemma edgeEntry_of_mk {V : Type} (K : Profile V) (hK : ValidProfile K)
    (e : Edge V) (i j : V) (he : e.val = s(i, j)) :
    edgeEntry K e = K i j := by
  unfold edgeEntry
  rw [he, Sym2.lift_mk]
  simp only
  rw [hK.1 j i]
  ring

private lemma edgeSign_of_mk {V : Type} (σ : Spin V) (e : Edge V) (i j : V)
    (he : e.val = s(i, j)) :
    edgeSign σ e = sign (σ i) * sign (σ j) := by
  unfold edgeSign
  rw [he, Sym2.lift_mk]

private lemma profileExtend_self {V : Type} [DecidableEq V] (i : V)
    (s : Spin (Outside i) × Bool) :
    profileExtend i s i = s.2 := by
  simp [profileExtend]

private lemma profileExtend_out {V : Type} [DecidableEq V] (i : V)
    (s : Spin (Outside i) × Bool) (j : Outside i) :
    profileExtend i s j.val = s.1 j := by
  simp [profileExtend, j.property]

public theorem profileBondTerms : Parisi.profileBondTermsStatement := by
  intro p V _ K i hK τ b j
  refine ⟨?_, ?_⟩
  · unfold profileBond
    simp only [amplitudes, Sum.elim_inr]
    rw [edgeEntry_of_mk K hK _ i j.val rfl]
  · unfold profileBond
    simp only [feature, Sum.elim_inr]
    rw [edgeSign_of_mk (profileExtend i (τ, b)) _ i j.val rfl,
      profileExtend_self i (τ, b), profileExtend_out i (τ, b) j]

end Parisi.Profile.Proofs
