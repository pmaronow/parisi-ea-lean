module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open Parisi

private theorem ppe_inner_iff {d : Dim} {L : Side} {U : Finset (Torus d L)}
    {c : Features (Torus d L)} {x y : Torus d L} (h : Parisi.PP.E.Link c x y) :
    Parisi.PP.E.Inner U c ↔ x ∈ U ∧ y ∈ U := by
  obtain ⟨hd, e, hc, he⟩ := h
  constructor
  · rintro ⟨x', hx', y', hy', hl⟩
    obtain ⟨_, e', hc', he'⟩ := hl
    have hee : e' = e := Sum.inr.inj (hc'.symm.trans hc)
    have hs : s(x, y) = s(x', y') := by
      rw [← he, ← he', hee]
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hx', h2 ▸ hy'⟩
    · exact ⟨h1 ▸ hy', h2 ▸ hx'⟩
  · rintro ⟨hx, hy⟩
    unfold Parisi.PP.E.Inner
    exact ⟨x, hx, y, hy, hd, e, hc, he⟩

private theorem ppe_feature_eq {d : Dim} {L : Side} (σ : Spin (Torus d L))
    {c : Features (Torus d L)} {x y : Torus d L} (h : Parisi.PP.E.Link c x y) :
    feature σ c = sign (σ x) * sign (σ y) := by
  obtain ⟨_, e, hc, he⟩ := h
  rw [hc]
  show edgeSign σ e = _
  simp only [edgeSign, he, Sym2.lift_mk]

public theorem PPEEndpoints : Parisi.PPEEndpointsStatement := by
  intro d L c x y h
  exact ⟨fun U => ppe_inner_iff h, fun σ => ppe_feature_eq σ h⟩

end Parisi.PinProducts.Proofs
