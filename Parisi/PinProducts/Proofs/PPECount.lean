module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open scoped Classical

private lemma mem_of_selector_ne_idle {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (S T : Fin k → Finset (Parisi.Torus d L))
    (m : Parisi.PP.E.Request T → Parisi.Features (Parisi.Torus d L))
    (c : Parisi.Features (Parisi.Torus d L))
    (h : Parisi.PP.E.selector S T m c ≠ Parisi.PP.Tag.idle) :
    c ∈ Finset.univ.filter (Parisi.PP.E.Inner (Parisi.PP.total S)) ∨ c ∈ Finset.univ.image m := by
  unfold Parisi.PP.E.selector at h
  split_ifs at h with h1 h2 h3 <;> first
    | exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ‹_›⟩)
    | exact Or.inr (by assumption)
    | exact absurd rfl h

private lemma image_card_le_request {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (T : Fin k → Finset (Parisi.Torus d L))
    (m : Parisi.PP.E.Request T → Parisi.Features (Parisi.Torus d L)) :
    (Finset.univ.image m).card ≤ ∑ i, (T i).card := by
  calc (Finset.univ.image m).card
      ≤ (Finset.univ : Finset (Parisi.PP.E.Request T)).card := Finset.card_image_le
    _ = Fintype.card (Parisi.PP.E.Request T) := Finset.card_univ
    _ = ∑ i, Fintype.card (T i) := by rw [Fintype.card_sigma]
    _ = ∑ i, (T i).card := Finset.sum_congr rfl fun i _ => Fintype.card_coe (T i)

public theorem PPECount : Parisi.PPECountStatement := by
  intro d L B k S T m hsub hint
  have hinner : (Finset.univ.filter (Parisi.PP.E.Inner (Parisi.PP.total S))).card ≤ B.card ^ 2 :=
    le_trans hint (Nat.pow_le_pow_left (Finset.card_le_card hsub) 2)
  have hsupp : Finset.univ.filter (fun c => Parisi.PP.E.selector S T m c ≠ Parisi.PP.Tag.idle) ⊆
      Finset.univ.filter (Parisi.PP.E.Inner (Parisi.PP.total S)) ∪ Finset.univ.image m := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_union]
    exact mem_of_selector_ne_idle S T m c hc.2
  calc Parisi.PP.cost (Parisi.PP.E.selector S T m)
      = (Finset.univ.filter (fun c => Parisi.PP.E.selector S T m c ≠ Parisi.PP.Tag.idle)).card := rfl
    _ ≤ (Finset.univ.filter (Parisi.PP.E.Inner (Parisi.PP.total S)) ∪ Finset.univ.image m).card :=
        Finset.card_le_card hsupp
    _ ≤ (Finset.univ.filter (Parisi.PP.E.Inner (Parisi.PP.total S))).card
          + (Finset.univ.image m).card := Finset.card_union_le _ _
    _ ≤ B.card ^ 2 + ∑ i, (T i).card := Nat.add_le_add hinner (image_card_le_request T m)

end Parisi.PinProducts.Proofs
