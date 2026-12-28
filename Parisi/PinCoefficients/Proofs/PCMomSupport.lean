module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

private theorem edgeSign_flip_of_disjoint {V : Type} [DecidableEq V]
    (A : Finset V) (σ : Parisi.Spin V) (e : Parisi.Edge V) (h : ∀ x ∈ e.val, x ∉ A) :
    Parisi.edgeSign (Parisi.PC.Mom.flip A σ) e = Parisi.edgeSign σ e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | h x y =>
    have hx : x ∉ A := h x (Sym2.mem_mk_left x y)
    have hy : y ∉ A := h y (Sym2.mem_mk_right x y)
    simp [Parisi.edgeSign, Parisi.PC.Mom.flip, hx, hy]

private theorem mem_incident_inr {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (e : Parisi.Edge (Parisi.Torus d L)) :
    Sum.inr e ∈ Parisi.Spatial.incident B ↔
      0 < Parisi.edgeEntry (Parisi.torusK d L) e ∧ ∃ x ∈ B, x ∈ e.val := by
  simp [Parisi.Spatial.incident]

public theorem PCMomSupport : Parisi.PCMomSupportStatement := by
  intro p d L B A hAB σ c hc
  rcases c with x | e
  · rfl
  · have hnot : ¬ (0 < Parisi.edgeEntry (Parisi.torusK d L) e ∧ ∃ x ∈ B, x ∈ e.val) :=
      fun h => hc ((mem_incident_inr B e).2 h)
    show Parisi.amplitudes p (Parisi.torusK d L) (Sum.inr e) *
      (Parisi.edgeSign (Parisi.PC.Mom.flip A σ) e - Parisi.edgeSign σ e) = 0
    by_cases hpos : 0 < Parisi.edgeEntry (Parisi.torusK d L) e
    · have hnoA : ∀ x ∈ e.val, x ∉ A := fun x hx hxA =>
        hnot ⟨hpos, x, hAB hxA, hx⟩
      rw [edgeSign_flip_of_disjoint A σ e hnoA, sub_self, mul_zero]
    · have hamp : Parisi.amplitudes p (Parisi.torusK d L) (Sum.inr e) = 0 := by
        unfold Parisi.amplitudes
        rw [Sum.elim_inr, Real.sqrt_eq_zero']
        have hle : Parisi.edgeEntry (Parisi.torusK d L) e ≤ 0 := not_lt.mp hpos
        nlinarith [p.ht]
      rw [hamp, zero_mul]

end Parisi.PinCoefficients.Proofs
