module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open scoped Classical

private theorem torusDist_self_zero {d : Parisi.Dim} {L : Parisi.Side} (x : Parisi.Torus d L) :
    Parisi.torusDist x x = 0 := by
  simp [Parisi.torusDist]

private theorem torusDist_comm_eq {d : Parisi.Dim} {L : Parisi.Side} (x y : Parisi.Torus d L) :
    Parisi.torusDist x y = Parisi.torusDist y x := by
  unfold Parisi.torusDist
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

private theorem torusK_pos_dist {d : Parisi.Dim} {L : Parisi.Side} {x y : Parisi.Torus d L}
    (h : 0 < Parisi.torusK d L x y) : Parisi.torusDist x y = 1 := by
  by_contra hne
  unfold Parisi.torusK at h
  simp [hne] at h

private theorem torusK_pos_of_dist {d : Parisi.Dim} {L : Parisi.Side} {x y : Parisi.Torus d L}
    (h : Parisi.torusDist x y = 1) : 0 < Parisi.torusK d L x y := by
  unfold Parisi.torusK
  simp only [h, ite_true]
  have hd : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  exact inv_pos.mpr (mul_pos two_pos hd)

private theorem edgeEntry_of_val {d : Parisi.Dim} {L : Parisi.Side} {e : Parisi.Edge (Parisi.Torus d L)}
    {x y : Parisi.Torus d L} (he : e.val = s(x, y)) :
    Parisi.edgeEntry (Parisi.torusK d L) e =
      (Parisi.torusK d L x y + Parisi.torusK d L y x) / 2 := by
  unfold Parisi.edgeEntry
  rw [he]
  rfl

private theorem exists_edge_of_dist {d : Parisi.Dim} {L : Parisi.Side} {x y : Parisi.Torus d L}
    (h : Parisi.torusDist x y = 1) : ∃ e : Parisi.Edge (Parisi.Torus d L), e.val = s(x, y) := by
  refine ⟨⟨s(x, y), fun hd => ?_⟩, rfl⟩
  have hxy : x = y := Sym2.mk_isDiag_iff.mp hd
  simp [hxy, torusDist_self_zero] at h

private theorem dist_of_incident_entry {d : Parisi.Dim} {L : Parisi.Side} {e : Parisi.Edge (Parisi.Torus d L)}
    {x : Parisi.Torus d L} (hpos : 0 < Parisi.edgeEntry (Parisi.torusK d L) e)
    (hx : x ∈ e.val) : ∃ y, Parisi.torusDist x y = 1 ∧ e.val = s(x, y) := by
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  refine ⟨y, ?_, hy⟩
  rw [edgeEntry_of_val hy] at hpos
  rcases lt_or_ge 0 (Parisi.torusK d L x y) with h1 | h1
  · exact torusK_pos_dist h1
  · have h2 : 0 < Parisi.torusK d L y x := by linarith
    exact (torusDist_comm_eq x y).trans (torusK_pos_dist h2)

public theorem PPEIncident : Parisi.PPEIncidentStatement := by
  intro d L
  refine ⟨fun x y h => ?_, fun U c => ?_⟩
  · obtain ⟨e, he⟩ := exists_edge_of_dist h
    refine ⟨Sum.inr e, ?_⟩
    unfold Parisi.PP.E.Link
    exact ⟨h, e, rfl, he⟩
  · constructor
    · intro hc
      rcases c with v | e
      · simp [Parisi.Spatial.incident] at hc
      · unfold Parisi.Spatial.incident at hc
        obtain ⟨hpos, x, hxU, hx⟩ := (Finset.mem_filter.mp hc).2
        obtain ⟨y, hxy, he⟩ := dist_of_incident_entry hpos hx
        refine ⟨x, hxU, y, ?_⟩
        unfold Parisi.PP.E.Link
        exact ⟨hxy, e, rfl, he⟩
    · rintro ⟨x, hxU, y, hl⟩
      unfold Parisi.PP.E.Link at hl
      obtain ⟨hd, e, rfl, he⟩ := hl
      unfold Parisi.Spatial.incident
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show 0 < Parisi.edgeEntry (Parisi.torusK d L) e ∧ ∃ z ∈ U, z ∈ e.val
      refine ⟨?_, x, hxU, ?_⟩
      · rw [edgeEntry_of_val he]
        have hyx : Parisi.torusDist y x = 1 := (torusDist_comm_eq y x).trans hd
        have h1 := torusK_pos_of_dist hd
        have h2 := torusK_pos_of_dist hyx
        linarith
      · rw [he]
        exact Sym2.mem_mk_left x y

end Parisi.PinProducts.Proofs
