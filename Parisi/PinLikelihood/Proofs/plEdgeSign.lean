module
public import Parisi.PinLikelihood.Statements.Pin

namespace Parisi.PinLikelihood.Proofs

open scoped Classical

private theorem pin_sign {V : Type} {B : Finset V} {σ : Parisi.Spin V}
    (hσ : σ ∈ Parisi.pinEvent B) {x : V} (hx : x ∈ B) : Parisi.sign (σ x) = 1 := by
  have h : ∀ y ∈ B, σ y = true := hσ
  simp [Parisi.sign, h x hx]

private theorem edge_sum {d : Parisi.Dim} {L : Parisi.Side} (B : Finset (Parisi.Torus d L))
    (σ : Parisi.Spin (Parisi.Torus d L)) (hσ : σ ∈ Parisi.pinEvent B)
    (e : Parisi.Edge (Parisi.Torus d L)) (x w : Parisi.Torus d L)
    (hw : e.val = s(x, w)) (hxB : x ∈ B) :
    (∑ y : Parisi.Torus d L, if y ∉ B ∧ y ∈ e.val then Parisi.sign (σ y) - 1 else 0) =
      Parisi.sign (σ w) - 1 := by
  simp only [hw]
  refine (Finset.sum_eq_single w ?_ ?_).trans ?_
  · intro y _ hyw
    split_ifs with h
    · exfalso
      obtain ⟨hyB, hye⟩ := h
      rcases Sym2.mem_iff.1 hye with h' | h'
      · exact hyB (by rw [h']; exact hxB)
      · exact hyw h'
    · rfl
  · intro h
    exact absurd (Finset.mem_univ w) h
  · by_cases hwB : w ∈ B
    · simp [hwB, pin_sign hσ hwB]
    · have hmem : w ∈ s(x, w) := Sym2.mem_mk_right x w
      simp [hwB, hmem]

public theorem plEdgeSign : Parisi.plEdgeSignStatement := by
  intro d L B σ hσ e
  by_cases hinc : Sum.inr e ∈ Parisi.Spatial.incident B
  · have hk : 1 - Parisi.plKeep B e = 1 := by
      unfold Parisi.plKeep
      simp [hinc]
    rw [hk, one_mul]
    obtain ⟨x, hxB, hxe⟩ : ∃ x ∈ B, x ∈ e.val := by
      have h := hinc
      simp only [Parisi.Spatial.incident, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h.2
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hxe
    have hE : Parisi.edgeSign σ e = Parisi.sign (σ w) := by
      unfold Parisi.edgeSign
      rw [hw]
      simp [pin_sign hσ hxB]
    simp only [hinc, true_and]
    rw [hE, edge_sum B σ hσ e x w hw hxB]
  · have hk : 1 - Parisi.plKeep B e = 0 := by
      unfold Parisi.plKeep
      simp [hinc]
    rw [hk, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with h
    · exact absurd h.2.1 hinc
    · rfl

end Parisi.PinLikelihood.Proofs
