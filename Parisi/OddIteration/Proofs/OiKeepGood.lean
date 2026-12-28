module
public import Parisi.OddIteration.Statements.Pinned

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem oi_slots_succ (x : OiData d L) (t : ℕ) :
    x.slots t + 4 * x.m = x.slots (t+1) := by
  simp only [OiData.slots]
  ring

private theorem oi_sites_succ (x : OiData d L) (t : ℕ) :
    x.sites t + 6 * x.m = x.sites (t+1) := by
  simp only [OiData.sites]
  ring

private theorem oi_rad_succ (x : OiData d L) (t : ℕ) :
    8 * x.rad t + 4 * x.m + 3 = x.rad (t+1) := by
  rfl

public theorem OiKeepGood : Parisi.oiKeepGoodStatement := by
  unfold Parisi.oiKeepGoodStatement
  intro hF hS d L x t N E F hsp hw hpt
  obtain ⟨_, hN, hV, hRc, _⟩ := hsp
  obtain ⟨hsig, hcv, hcw⟩ := hpt
  have hslots := oi_slots_succ x t
  have hsites := oi_sites_succ x t
  have hrad := oi_rad_succ x t
  have hN' : x.slots t + 4 * x.m ≤ x.capN := by
    rw [hslots]; exact hN
  have hV' : x.sites t + 6 * x.m ≤ x.capV := by
    rw [hsites]; exact hV
  have hR' : 8 * x.rad t + 4 * x.m + 3 ≤ x.capR := by
    rw [hrad]; exact hRc
  have hNv : N.width + 6 * x.m ≤ x.capV := by
    omega
  unfold Parisi.oiGood Parisi.oiKeep
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hok, hlen, _, _⟩ := hsig a ha
    have hchw : chainWidth a.2.chain ≤ N.width + 6 * x.m := by
      obtain ⟨_, h, _, _⟩ := hok
      exact h
    refine ⟨hlen, ?_, ?_⟩
    · exact hS hF d L a.2 x.r x.m (x.slots t + 4 * x.m) (N.width + 6 * x.m)
        (8 * x.rad t + 4 * x.m + 3) x.capN x.capV x.capR hN' hNv hR' hok
    · omega
  · exact hF d L E.correction (x.slots t + 4 * x.m) (8 * x.rad t + 4 * x.m + 3)
      x.capN x.capR hN' hR' hcv
  · exact hcw.trans hV'

end Parisi.OddIteration.Proofs
