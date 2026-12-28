module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

open Parisi

private theorem abs_u_le_one {V : Type} (σ : ℕ → Parisi.Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| ≤ 1 := by
  unfold Parisi.u
  cases σ i x <;> cases σ j x <;> simp [Parisi.sign]

private theorem unit_test_site {d : Parisi.Dim} {L : Parisi.Side} (z : Parisi.Torus d L) :
    Parisi.Spatial.UnitTest (fun σ : Parisi.Spatial.Config d L => Parisi.u σ 0 1 z) := by
  unfold Parisi.Spatial.UnitTest
  intro σ
  exact abs_u_le_one σ 0 1 z

private theorem at_sites_site {d : Parisi.Dim} {L : Parisi.Side} (z : Parisi.Torus d L) :
    Parisi.Spatial.AtSites 2 ({z} : Finset (Parisi.Torus d L))
      (fun σ : Parisi.Spatial.Config d L => Parisi.u σ 0 1 z) := by
  unfold Parisi.Spatial.AtSites
  intro σ τ h
  have h0 : σ 0 z = τ 0 z := h 0 (by norm_num) z (Finset.mem_singleton_self z)
  have h1 : σ 1 z = τ 1 z := h 1 (by norm_num) z (Finset.mem_singleton_self z)
  show Parisi.u σ 0 1 z = Parisi.u τ 0 1 z
  unfold Parisi.u
  rw [h0, h1]

private theorem mb_input_mass (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.Spatial.Form.mass (Parisi.mbInput d L) = 1 := by
  have h1 : |(1/2 : ℝ)| = 1/2 := abs_of_pos (by norm_num)
  have h2 : |-(1/2 : ℝ)| = 1/2 := by rw [abs_neg, h1]
  unfold Parisi.Spatial.Form.mass
  simp only [Parisi.mbInput, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
  norm_num

public theorem MbSmall : Parisi.MbSmallStatement := by
  unfold Parisi.MbSmallStatement
  intro d L hU
  unfold Parisi.mbUnit at hU
  obtain ⟨_, hrad, _, hrad0⟩ := hU
  unfold Parisi.Spatial.Form.Small Parisi.Spatial.Form.Valid
  refine ⟨fun a ha => ?_, (mb_input_mass d L).le⟩
  simp [Parisi.mbInput] at ha
  rcases ha with rfl | rfl
  · refine ⟨unit_test_site (d := d) (L := L) 0, at_sites_site (d := d) (L := L) 0, ?_, ?_⟩
    · show ({0} : Finset (Parisi.Torus d L)).card ≤ 1
      exact (Finset.card_singleton _).le
    · intro x hx
      have hx' : x = 0 := Finset.mem_singleton.mp hx
      subst hx'
      omega
  · refine ⟨unit_test_site (d := d) (L := L) (Parisi.Spatial.unit d L),
      at_sites_site (d := d) (L := L) (Parisi.Spatial.unit d L), ?_, ?_⟩
    · show ({Parisi.Spatial.unit d L} : Finset (Parisi.Torus d L)).card ≤ 1
      exact (Finset.card_singleton _).le
    · intro x hx
      have hx' : x = Parisi.Spatial.unit d L := Finset.mem_singleton.mp hx
      subst hx'
      omega

end Parisi.MomentBound.Proofs
