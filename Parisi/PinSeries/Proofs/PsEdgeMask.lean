module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open scoped Classical

private theorem sym2_entry_nonneg {V : Type} (K : Parisi.Profile V) (hK : ∀ x y, 0 ≤ K x y)
    (s : Sym2 V) :
    0 ≤ Sym2.lift ⟨fun i j => (K i j + K j i) / 2, fun _ _ => by simp only [add_comm]⟩ s := by
  refine Sym2.inductionOn s ?_
  intro i j
  exact div_nonneg (add_nonneg (hK i j) (hK j i)) zero_le_two

private theorem edgeEntry_nonneg' {V : Type} (K : Parisi.Profile V) (hK : ∀ x y, 0 ≤ K x y)
    (e : Parisi.Edge V) : 0 ≤ Parisi.edgeEntry K e :=
  sym2_entry_nonneg K hK e.val

private theorem touch_le {V : Type} [DecidableEq V] (K : Parisi.Profile V)
    (hK : ∀ x y, 0 ≤ K x y) (B : Finset V) (e : Parisi.Edge V) :
    (if ∃ x ∈ B, x ∈ e.val then Parisi.edgeEntry K e else 0) ≤
      ∑ x ∈ B, (if x ∈ e.val then Parisi.edgeEntry K e else 0) := by
  have hf : 0 ≤ Parisi.edgeEntry K e := edgeEntry_nonneg' K hK e
  split_ifs with hc
  · obtain ⟨x0, hB, he⟩ := hc
    have h1 : (if x0 ∈ e.val then Parisi.edgeEntry K e else 0) ≤
        ∑ x ∈ B, (if x ∈ e.val then Parisi.edgeEntry K e else 0) :=
      Finset.single_le_sum (f := fun x => if x ∈ e.val then Parisi.edgeEntry K e else 0)
        (fun x _ => by split_ifs <;> linarith) hB
    have h0 : (if x0 ∈ e.val then Parisi.edgeEntry K e else 0) = Parisi.edgeEntry K e := by
      simp [he]
    linarith
  · exact Finset.sum_nonneg (fun x _ => by split_ifs <;> linarith)

public theorem PsEdgeMask : Parisi.PsEdgeMaskStatement := by
  intro hrow d L K hK hsum B
  have hnn : ∀ x y, 0 ≤ K x y := by
    obtain ⟨_, h, _⟩ := hK
    exact h
  calc (∑ e : Parisi.Edge (Parisi.Torus d L),
          if ∃ x ∈ B, x ∈ e.val then Parisi.edgeEntry K e else 0)
      ≤ ∑ e : Parisi.Edge (Parisi.Torus d L),
          ∑ x ∈ B, (if x ∈ e.val then Parisi.edgeEntry K e else 0) :=
        Finset.sum_le_sum (fun e _ => touch_le K hnn B e)
    _ = ∑ x ∈ B, ∑ e : Parisi.Edge (Parisi.Torus d L),
          (if x ∈ e.val then Parisi.edgeEntry K e else 0) := Finset.sum_comm
    _ = ∑ x ∈ B, ∑ y, K x y :=
        Finset.sum_congr rfl (fun x _ => hrow d L K hK x)
    _ = ∑ x ∈ B, (1 : ℝ) := Finset.sum_congr rfl (fun x _ => hsum x)
    _ = (B.card : ℝ) := by simp

end Parisi.PinSeries.Proofs
