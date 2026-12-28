module
public import Parisi.OddIteration.Statements.Stage

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem oi_slots_succ (x : OiData d L) (t : ℕ) :
    x.slots (t+1) = x.slots t + 4*x.m := by
  unfold OiData.slots
  ring

private theorem oi_sites_succ (x : OiData d L) (t : ℕ) :
    x.sites (t+1) = x.sites t + 6*x.m := by
  unfold OiData.sites
  ring

private theorem oi_rad_succ (x : OiData d L) (t : ℕ) :
    x.rad (t+1) = 8 * x.rad t + 4*x.m + 3 := rfl

public theorem OiChildren : Parisi.oiChildrenStatement := by
  intro d L x t N E u hres hu a ha
  unfold Parisi.oiResult Parisi.Spatial.outcome at hres
  obtain ⟨-, -, hch⟩ := hres
  obtain ⟨hok, hends, hlen⟩ := hch a ha
  obtain ⟨h1, h2, h3, h4⟩ := hok
  have hw : a.2.width ≤ N.width + 6*x.m := h4
  have hsl := oi_slots_succ x t
  have hsi := oi_sites_succ x t
  have hrd := oi_rad_succ x t
  have hwid : u + a.2.width ≤ x.sites (t+1) := by
    omega
  have hOK : Node.OK a.2 x.r (x.slots (t+1)) (x.sites (t+1)) (x.rad (t+1)) := by
    rw [hsl, hrd]
    refine ⟨h1, h2, h3, ?_⟩
    omega
  exact ⟨hlen, ⟨hOK, hends⟩, hwid⟩

end Parisi.OddIteration.Proofs
