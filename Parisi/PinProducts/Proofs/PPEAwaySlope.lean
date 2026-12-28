module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open scoped Classical

private lemma edgeSign_congr_of_agree {V : Type} (σ τ : Parisi.Spin V) (e : Parisi.Edge V)
    (h : ∀ x ∈ e.val, σ x = τ x) : Parisi.edgeSign σ e = Parisi.edgeSign τ e := by
  obtain ⟨z, hz⟩ := e
  revert h hz
  induction z using Sym2.ind
  next a b =>
    intro hz h
    simp only [Parisi.edgeSign, Sym2.lift_mk]
    rw [h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)]

private lemma delta_eq_zero_of_not_incident {d : Parisi.Dim} {L : Parisi.Side}
    (B A U : Finset (Parisi.Torus d L)) (σ : Parisi.Spin (Parisi.Torus d L))
    (c : Parisi.Features (Parisi.Torus d L))
    (hA : A ⊆ U) (hc : c ∉ Parisi.Spatial.incident U) :
    Parisi.PP.delta B A σ c = 0 := by
  unfold Parisi.PP.delta
  split_ifs with hB
  · rcases c with _ | e
    · exact absurd hB (by simp [Parisi.Spatial.incident])
    · obtain ⟨_, hpos, y, hyB, hye⟩ := Finset.mem_filter.mp hB
      have hagree : ∀ x ∈ e.val, Parisi.PP.force B A σ x = Parisi.PP.force B ∅ σ x := by
        intro x hx
        have hxA : x ∉ A := by
          intro hxA
          apply hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show _ from ⟨hpos, x, hA hxA, hx⟩⟩
        simp [Parisi.PP.force, hxA]
      have key := edgeSign_congr_of_agree _ _ e hagree
      show Parisi.edgeSign (Parisi.PP.force B A σ) e - Parisi.edgeSign (Parisi.PP.force B ∅ σ) e = 0
      rw [key, sub_self]
  · rfl

private lemma subset_total {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (S : Fin k → Finset (Parisi.Torus d L)) (l : Fin k) :
    S l ⊆ Parisi.PP.total S :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hx⟩

public theorem PPEAwaySlope : Parisi.PPEAwaySlopeStatement := by
  unfold Parisi.PPEAwaySlopeStatement
  intro d L B k S σ c hc
  unfold Parisi.PP.slope
  exact Finset.sum_eq_zero fun l _ =>
    delta_eq_zero_of_not_incident B (S l) (Parisi.PP.total S) (σ l) c (subset_total S l) hc

end Parisi.PinProducts.Proofs
