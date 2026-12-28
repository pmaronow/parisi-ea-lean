module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open Parisi Parisi.Spatial Parisi.PP.E

private theorem link_pair_eq {d : Dim} {L : Side} {c : Features (Torus d L)}
    {x y x' y' : Torus d L} (h : Link c x y) (h' : Link c x' y') :
    s(x, y) = s(x', y') := by
  obtain ⟨_, e, rfl, he⟩ := h
  obtain ⟨_, e', he0, he'⟩ := h'
  have hee : e = e' := Sum.inr.inj he0
  rw [hee] at he
  exact he.symm.trans he'

public theorem PPEMarks : Parisi.PPEMarksStatement := by
  intro d L B k S T hB hedge
  unfold Blocks at hB
  obtain ⟨hblk, hdisj⟩ := hB

  have hnb : ∀ a : Request T, ∃ x ∈ S a.1, torusDist x a.2.val = 1 := by
    intro a
    obtain ⟨_, _, _, hn⟩ := hblk a.1
    exact hn a.2.val a.2.property
  choose x hxS hxd using hnb

  have hlk : ∀ a : Request T, ∃ c, Link c (x a) a.2.val :=
    fun a => hedge _ _ (hxd a)
  choose m hm using hlk
  refine ⟨m, fun a => ⟨x a, hxS a, hm a⟩, ?_⟩
  intro a b hab
  rcases a with ⟨i, z⟩
  rcases b with ⟨j, w⟩
  have hb' : Link (m ⟨i, z⟩) (x ⟨j, w⟩) w.val := by
    rw [hab]
    exact hm ⟨j, w⟩
  have hs := Sym2.eq_iff.mp (link_pair_eq (hm ⟨i, z⟩) hb')
  rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
  ·
    have hij : i = j := by
      by_contra hne
      have hd := (hdisj i j hne).1
      exact Finset.disjoint_left.mp hd (hxS ⟨i, z⟩)
        (by rw [hp]; exact hxS ⟨j, w⟩)
    subst hij
    have hzw : z = w := Subtype.ext hq
    subst hzw
    rfl
  ·
    exfalso
    have hwB : w.val ∈ B := by
      rw [← hp]
      exact (hblk i).1 (hxS ⟨i, z⟩)
    exact Finset.disjoint_left.mp (hblk j).2.2.1 w.property hwB

end Parisi.PinProducts.Proofs
