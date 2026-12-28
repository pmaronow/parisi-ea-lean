module
public import Parisi.ComparisonRecursion.Statements.Telescope

namespace Parisi.ComparisonRecursion.Proofs

private theorem crmatch_aux {α : Type*} [DecidableEq α] (Z W : Finset α)
    (hc : Z.card ≤ W.card) (hs : ¬ Z ⊆ W) :
    ∃ b w' : α, b ∈ Z ∧ b ∉ W ∧ w' ∈ W ∧ w' ∉ Z ∧
      (insert w' (Z.erase b)).card = Z.card ∧
      ((insert w' (Z.erase b)) \ W).card + 1 = (Z \ W).card := by
  have hb : ∃ b, b ∈ Z ∧ b ∉ W := by
    by_contra h
    push Not at h
    exact hs (fun x hx => h x hx)
  have hw : ∃ w, w ∈ W ∧ w ∉ Z := by
    by_contra h
    push Not at h
    apply hs
    have hWZ : W ⊆ Z := fun x hx => h x hx
    have heq : W = Z := Finset.eq_of_subset_of_card_le hWZ hc
    intro x hx
    rw [heq]
    exact hx
  obtain ⟨b, hb, hbW⟩ := hb
  obtain ⟨w, hw, hwZ⟩ := hw
  have hwnot : w ∉ Z.erase b := fun h => hwZ (Finset.mem_of_mem_erase h)
  have hcard : (insert w (Z.erase b)).card = Z.card := by
    rw [Finset.card_insert_of_notMem hwnot, Finset.card_erase_add_one hb]
  have hdiff : (insert w (Z.erase b)) \ W = (Z \ W).erase b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨h1 | ⟨hxb, hxZ⟩, hxW⟩
      · subst h1
        exact absurd hw hxW
      · exact ⟨hxb, hxZ, hxW⟩
    · rintro ⟨hxb, hxZ, hxW⟩
      exact ⟨Or.inr ⟨hxb, hxZ⟩, hxW⟩
  refine ⟨b, w, hb, hbW, hw, hwZ, hcard, ?_⟩
  rw [hdiff, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hb, hbW⟩)]

public theorem CRMatch : Parisi.CRMatchStatement := by
  unfold Parisi.CRMatchStatement
  intro d L Z W hc hs
  exact crmatch_aux Z W hc hs

end Parisi.ComparisonRecursion.Proofs
