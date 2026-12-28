module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open scoped Classical

private theorem exists_witness_pair {d : Dim} {L : Side} {U : Finset (Parisi.Torus d L)}
    {c : Parisi.Features (Parisi.Torus d L)} (h : Parisi.PP.E.Inner U c) :
    ∃ q : ↥U × ↥U, Parisi.PP.E.Link c q.1.val q.2.val := by
  obtain ⟨x, hx, y, hy, hl⟩ := h
  exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hl⟩

private theorem link_unique {d : Dim} {L : Side} {c c' : Parisi.Features (Parisi.Torus d L)}
    {x y : Parisi.Torus d L} (h : Parisi.PP.E.Link c x y) (h' : Parisi.PP.E.Link c' x y) :
    c = c' := by
  obtain ⟨_, e, rfl, he⟩ := h
  obtain ⟨_, e', rfl, he'⟩ := h'
  have hee : e = e' := Subtype.ext (he.trans he'.symm)
  rw [hee]

public theorem PPEInnerCard : Parisi.PPEInnerCardStatement := by
  intro d L U
  have hw : ∀ c : {c // c ∈ Finset.univ.filter (Parisi.PP.E.Inner U)},
      ∃ q : ↥U × ↥U, Parisi.PP.E.Link c.1 q.1.val q.2.val := fun c =>
    exists_witness_pair (Finset.mem_filter.mp c.2).2
  choose f hf using hw
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha := hf a
    have hb := hf b
    rw [hab] at ha
    exact link_unique ha hb
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe] at hcard
  rw [pow_two]
  exact hcard

end Parisi.PinProducts.Proofs
