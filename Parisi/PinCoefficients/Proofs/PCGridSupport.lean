module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.PC
open scoped Classical

private theorem pcs_sites_card_le {d : Dim} {L : Side} (B : Finset (Torus d L))
    (hn : ∀ x : Torus d L, (neighbors x).val.card = 2 * d.val) :
    (gridSites B).card ≤ (2 * d.val + 1) * B.card := by
  unfold gridSites
  have h1 : (B.biUnion (fun x => (neighbors x).val)).card ≤ B.card * (2 * d.val) :=
    Finset.card_biUnion_le_card_mul B (fun x => (neighbors x).val) (2 * d.val)
      (fun x _ => (hn x).le)
  have h2 := Finset.card_union_le B (B.biUnion (fun x => (neighbors x).val))
  nlinarith

private theorem pcs_support_card_le {d : Dim} {L : Side} (B : Finset (Torus d L))
    (hn : ∀ x : Torus d L, (neighbors x).val.card = 2 * d.val)
    (hi : (Parisi.Spatial.incident B).card ≤ 2 * d.val * B.card) :
    (gridSupport B).card ≤ 5 * d.val * B.card := by
  unfold gridSupport
  have h1 := Finset.card_union_le (Parisi.Spatial.incident B)
    ((gridSites B).image (Sum.inl : Torus d L → Features (Torus d L)))
  have h2 : ((gridSites B).image (Sum.inl : Torus d L → Features (Torus d L))).card
      ≤ (gridSites B).card :=
    Finset.card_image_le
  have h3 := pcs_sites_card_le B hn
  have hd : 1 ≤ d.val := d.pos
  have h4 : B.card ≤ d.val * B.card := by nlinarith [hd, Nat.zero_le B.card]
  nlinarith

private theorem pcs_incident_pos {d : Dim} {L : Side} (p : Parameters)
    (B : Finset (Torus d L)) (c : Features (Torus d L))
    (hc : c ∈ Parisi.Spatial.incident B) :
    0 < amplitudes p (torusK d L) c := by
  rcases c with x | e
  · simp [Parisi.Spatial.incident] at hc
  · obtain ⟨_, hm⟩ := Finset.mem_filter.mp hc
    obtain ⟨h1, _⟩ := hm
    show 0 < Real.sqrt (p.t * edgeEntry (torusK d L) e)
    exact Real.sqrt_pos.mpr (mul_pos p.ht h1)

private theorem pcs_inl_pos {d : Dim} {L : Side} (p : Parameters) (x : Torus d L) :
    0 < amplitudes p (torusK d L) (Sum.inl x) := by
  show 0 < Real.sqrt p.γ
  exact Real.sqrt_pos.mpr p.hγ

private theorem pcs_support_pos {d : Dim} {L : Side} (p : Parameters)
    (B : Finset (Torus d L)) :
    ∀ c ∈ gridSupport B, 0 < amplitudes p (torusK d L) c := by
  intro c hc
  unfold gridSupport at hc
  rcases Finset.mem_union.mp hc with h | h
  · exact pcs_incident_pos p B c h
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact pcs_inl_pos p x

public theorem PCGridSupport : Parisi.PCGridSupportStatement := by
  unfold Parisi.PCGridSupportStatement
  intro p d L B hn hi
  unfold Parisi.PC.gridActive
  exact ⟨pcs_support_card_le B hn hi, pcs_support_pos p B⟩

end Parisi.PinCoefficients.Proofs
