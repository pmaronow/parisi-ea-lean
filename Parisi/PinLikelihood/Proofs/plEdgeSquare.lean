module
public import Parisi.PinLikelihood.Statements.Rows

namespace Parisi.PinLikelihood.Proofs

private lemma edgeEntry_nonneg_of_profile {V : Type} (K : Profile V)
    (hK : ValidProfile K) (e : Edge V) : 0 ≤ edgeEntry K e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.inductionOn with
  | hf i j =>
    show 0 ≤ (K i j + K j i) / 2
    have h1 := hK.2.1 i j
    have h2 := hK.2.1 j i
    linarith

private lemma mem_incident_iff_edge (d : Dim) (L : Side) (B : Finset (Torus d L))
    (e : Edge (Torus d L)) :
    Sum.inr e ∈ Spatial.incident B ↔
      0 < edgeEntry (torusK d L) e ∧ ∃ x ∈ B, x ∈ e.val := by
  unfold Spatial.incident
  simp

public theorem plEdgeSquare : Parisi.plEdgeSquareStatement := by
  unfold Parisi.plEdgeSquareStatement
  intro p d L hK B y hy e
  have hent : 0 ≤ edgeEntry (torusK d L) e :=
    edgeEntry_nonneg_of_profile (torusK d L) hK e
  split_ifs with hA
  · by_cases hpos : 0 < edgeEntry (torusK d L) e
    · have hmem : Sum.inr e ∈ Spatial.incident B :=
        (mem_incident_iff_edge d L B e).2 ⟨hpos, hA.2⟩
      have hrow : plRow p B y (Sum.inr e) =
          Real.sqrt (p.t * edgeEntry (torusK d L) e) := by
        simp only [plRow, Sum.elim_inr, amplitudes]
        split_ifs with hc <;> first
          | rfl
          | exact (hc ⟨hy, hmem, hA.1⟩).elim
      rw [hrow, Real.sq_sqrt (mul_nonneg p.ht.le hent)]
    · have hz : edgeEntry (torusK d L) e = 0 :=
        le_antisymm (not_lt.1 hpos) hent
      have hrow : plRow p B y (Sum.inr e) = 0 := by
        simp only [plRow, Sum.elim_inr]
        split_ifs with hc <;> first
          | rfl
          | exact (hpos ((mem_incident_iff_edge d L B e).1 hc.2.1).1).elim
      rw [hrow, hz]
      simp
  · have hrow : plRow p B y (Sum.inr e) = 0 := by
      simp only [plRow, Sum.elim_inr]
      split_ifs with hc <;> first
        | rfl
        | exact (hA ⟨hc.2.2, ((mem_incident_iff_edge d L B e).1 hc.2.1).2⟩).elim
    rw [hrow]
    simp

end Parisi.PinLikelihood.Proofs
