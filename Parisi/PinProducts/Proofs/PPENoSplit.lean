module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

private theorem mem_total_iff {d : Parisi.Dim} {L : Parisi.Side} {j : ℕ}
    (D : Fin j → Finset (Parisi.Torus d L)) (z : Parisi.Torus d L) :
    z ∈ Parisi.PP.total D ↔ ∃ l, z ∈ D l := by
  simp [Parisi.PP.total]

private theorem connected_of_blocks {d : Parisi.Dim} {L : Parisi.Side}
    {B : Finset (Parisi.Torus d L)} {k : ℕ}
    {S T : Fin k → Finset (Parisi.Torus d L)}
    (h : Parisi.Spatial.Blocks B S T) (i : Fin k) :
    Parisi.Spatial.ConnectedBlock (S i) := by
  unfold Parisi.Spatial.Blocks at h
  exact (h.1 i).2.1

private theorem no_split {d : Parisi.Dim} {L : Parisi.Side}
    {k j : ℕ} {S : Fin k → Finset (Parisi.Torus d L)}
    {D : Fin j → Finset (Parisi.Torus d L)}
    (hCov : Parisi.PP.Cover (Parisi.PP.total S) D)
    (hAgree : Parisi.PP.E.Agree S D) (i : Fin k)
    (hconn : Parisi.Spatial.ConnectedBlock (S i))
    (l : Fin j) (hx0 : ∃ x0 ∈ S i, x0 ∈ D l) :
    S i ⊆ D l := by
  unfold Parisi.PP.Cover at hCov
  obtain ⟨_, hdisj, htot⟩ := hCov
  unfold Parisi.PP.E.Agree at hAgree
  obtain ⟨_hne, hcut⟩ := hconn

  have hmemD : ∀ z ∈ Parisi.PP.total S, ∃ r, z ∈ D r := by
    intro z hz
    rw [← htot, mem_total_iff] at hz
    exact hz

  have hmemS : ∀ z ∈ S i, z ∈ Parisi.PP.total S := by
    intro z hz
    rw [mem_total_iff]
    exact ⟨i, hz⟩
  by_contra hnot
  obtain ⟨x0, hx0S, hx0D⟩ := hx0
  have hAss : (S i ∩ D l) ⊂ S i := by
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro hsub
    exact hnot (fun z hz => (Finset.mem_inter.mp (hsub hz)).2)
  have hAne : (S i ∩ D l).Nonempty :=
    ⟨x0, Finset.mem_inter.mpr ⟨hx0S, hx0D⟩⟩
  obtain ⟨x, hxA, y, hyS, hyA, hxy⟩ := hcut (S i ∩ D l) hAss hAne
  have hxS : x ∈ S i := (Finset.mem_inter.mp hxA).1
  have hxDl : x ∈ D l := (Finset.mem_inter.mp hxA).2
  have hyDl : y ∉ D l := fun h => hyA (Finset.mem_inter.mpr ⟨hyS, h⟩)

  have hTogS : Parisi.PP.E.Together S x y := by
    unfold Parisi.PP.E.Together
    exact ⟨i, hxS, hyS⟩
  have hTogD := (hAgree x (hmemS x hxS) y (hmemS y hyS) hxy).1 hTogS
  unfold Parisi.PP.E.Together at hTogD
  obtain ⟨r, hxr, hyr⟩ := hTogD
  have hrl : r = l := by
    by_contra hne'
    exact Finset.disjoint_left.mp (hdisj r l hne') hxr hxDl
  subst hrl
  exact hyDl hyr

public theorem PPENoSplit : Parisi.PPENoSplitStatement := by
  intro d L B k S T hB j D hCov hAgree i
  have hconn := connected_of_blocks hB i
  obtain ⟨x0, hx0⟩ := hconn.1
  have hx0T : x0 ∈ Parisi.PP.total S := by
    rw [mem_total_iff]
    exact ⟨i, hx0⟩
  have hx0D : ∃ l, x0 ∈ D l := by
    unfold Parisi.PP.Cover at hCov
    obtain ⟨_, _, htot⟩ := hCov
    rw [← htot, mem_total_iff] at hx0T
    exact hx0T
  obtain ⟨l, hl⟩ := hx0D
  exact ⟨l, no_split hCov hAgree i hconn l ⟨x0, hx0, hl⟩⟩

end Parisi.PinProducts.Proofs
