module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs
open scoped Classical

private theorem sym2Lift_sign_congr {V : Type} (σ τ : Parisi.Spin V) (B : Finset V)
    (hστ : ∀ x, x ∉ B → σ x = τ x) (s : Sym2 V) (hs : ∀ x, x ∈ s → x ∉ B) :
    (Sym2.lift ⟨fun i j => Parisi.sign (σ i) * Parisi.sign (σ j), fun _ _ => mul_comm _ _⟩ s : ℝ) =
      Sym2.lift ⟨fun i j => Parisi.sign (τ i) * Parisi.sign (τ j), fun _ _ => mul_comm _ _⟩ s := by
  induction s using Sym2.inductionOn with
  | hf a b =>
    have ha : σ a = τ a := hστ a (hs a (Sym2.mem_mk_left a b))
    have hb : σ b = τ b := hστ b (hs b (Sym2.mem_mk_right a b))
    show Parisi.sign (σ a) * Parisi.sign (σ b) = Parisi.sign (τ a) * Parisi.sign (τ b)
    rw [ha, hb]

private theorem edgeSign_congr_of_not_mem {V : Type} (σ τ : Parisi.Spin V) (B : Finset V)
    (hστ : ∀ x, x ∉ B → σ x = τ x) (e : Parisi.Edge V) (he : ∀ x, x ∈ e.val → x ∉ B) :
    Parisi.edgeSign σ e = Parisi.edgeSign τ e :=
  sym2Lift_sign_congr σ τ B hστ e.val he

private theorem feature_congr_of_not_touch {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (σ τ : Parisi.PsSpin d L)
    (hστ : ∀ x, x ∉ B → σ x = τ x) (j : Parisi.Features (Parisi.Torus d L))
    (hj : ¬ Parisi.psTouch B j) : Parisi.feature σ j = Parisi.feature τ j := by
  cases j with
  | inl x =>
    have hx : x ∉ B := fun hxB => hj hxB
    simp only [Parisi.feature, Sum.elim_inl, hστ x hx]
  | inr e =>
    have he : ∀ x, x ∈ e.val → x ∉ B := fun x hx hxB =>
      hj (show ∃ y ∈ B, y ∈ e.val from ⟨x, hxB, hx⟩)
    simp only [Parisi.feature, Sum.elim_inr]
    exact edgeSign_congr_of_not_mem σ τ B hστ e he

public theorem PsExteriorRows : Parisi.PsExteriorRowsStatement := by
  unfold Parisi.PsExteriorRowsStatement Parisi.psExteriorRows
  intro p d L r K i B σ τ hστ l j hj
  have hj' : ¬ Sum.elim (Parisi.psTouch B) (fun a : Parisi.PsIndex d L r => a.2.2 ∈ B) j := by
    intro h
    apply hj
    unfold Parisi.psMask
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
  show Sum.elim (Parisi.psPhysical p K σ) (Parisi.psMarkRow i (σ, l)) j =
    Sum.elim (Parisi.psPhysical p K τ) (Parisi.psMarkRow i (τ, l)) j
  cases j with
  | inl f =>
    have hf : ¬ Parisi.psTouch B f := hj'
    simp only [Sum.elim_inl]
    unfold Parisi.psPhysical
    rw [feature_congr_of_not_touch B σ τ hστ f hf]
  | inr a =>
    have ha : a.2.2 ∉ B := hj'
    simp only [Sum.elim_inr]
    simp only [Parisi.psMarkRow, hστ a.2.2 ha]

end Parisi.PinSeries.Proofs
