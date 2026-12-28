module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.Spatial
open scoped Classical

private theorem incident_singleton_key {d : Dim} {L : Side} (x : Torus d L)
    (c : Features (Torus d L)) (hc : c ∈ incident ({x} : Finset (Torus d L))) :
    ∃ e : Edge (Torus d L), c = Sum.inr e ∧ 0 < edgeEntry (torusK d L) e ∧ x ∈ e.val := by
  unfold incident at hc
  rw [Finset.mem_filter] at hc
  obtain ⟨-, hP⟩ := hc
  rcases c with a | e
  · simp at hP
  · refine ⟨e, rfl, ?_, ?_⟩
    · exact hP.1
    · obtain ⟨y, hy, hxy⟩ := hP.2
      rw [Finset.mem_singleton] at hy
      subst hy
      exact hxy

private theorem dist_one_of_entry_pos {d : Dim} {L : Side} (x z : Torus d L)
    (hsymm : ∀ x y : Torus d L, torusDist x y = torusDist y x)
    (e : Edge (Torus d L)) (he : e.val = s(x, z))
    (hpos : 0 < edgeEntry (torusK d L) e) : torusDist x z = 1 := by
  by_contra hne
  have h1 : torusK d L x z = 0 := by
    simp [torusK, hne]
  have h2 : torusK d L z x = 0 := by
    simp [torusK, hsymm z x, hne]
  have h0 : edgeEntry (torusK d L) e = 0 := by
    unfold edgeEntry
    rw [he]
    simp [h1, h2]
  linarith

public theorem PCStarCount : Parisi.PCStarCountStatement := by
  intro d L hsymm hnb x
  have hcard : (neighbors x).val.card = 2 * d.val := (hnb x).1
  have hmem : ∀ y, y ∈ (neighbors x).val ↔ torusDist x y = 1 := (hnb x).2
  have hle : (incident ({x} : Finset (Torus d L))).card ≤
      ((neighbors x).val.image fun z => s(x, z)).card := by
    apply Finset.card_le_card_of_injOn
      (fun c : Features (Torus d L) => Sum.elim (fun _ => s(x, x)) (fun e => e.val) c)
    · intro c hc
      rw [Finset.mem_coe] at hc
      obtain ⟨e, rfl, hpos, hxe⟩ := incident_singleton_key x c hc
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hxe
      have hd : torusDist x z = 1 := dist_one_of_entry_pos x z hsymm e hz hpos
      rw [Finset.mem_coe]
      show e.val ∈ _
      rw [hz]
      exact Finset.mem_image.mpr ⟨z, (hmem z).mpr hd, rfl⟩
    · intro c1 hc1 c2 hc2 h
      rw [Finset.mem_coe] at hc1 hc2
      obtain ⟨e1, rfl, -, -⟩ := incident_singleton_key x c1 hc1
      obtain ⟨e2, rfl, -, -⟩ := incident_singleton_key x c2 hc2
      have h12 : e1.val = e2.val := h
      rw [Subtype.ext h12]
  calc (incident ({x} : Finset (Torus d L))).card
      ≤ ((neighbors x).val.image fun z => s(x, z)).card := hle
    _ ≤ (neighbors x).val.card := Finset.card_image_le
    _ = 2 * d.val := hcard

end Parisi.PinCoefficients.Proofs
