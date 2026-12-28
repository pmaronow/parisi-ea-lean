module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem radius_facts (hg : Parisi.Contracts.GeometryStatement)
    (d : Dim) (L : Side) :
    (∀ b z : Torus d L, radius (b + z) ≤ radius b + radius z) ∧
    (∀ b z : Torus d L, radius (b - z) ≤ radius b + radius z) := by
  obtain ⟨-, -, hL⟩ := hg d
  obtain ⟨⟨-, hsym, htri, -⟩, -, -, -, htr, -, -, -⟩ := hL L
  refine ⟨fun b z => ?_, fun b z => ?_⟩
  · have e := htr (0 : Torus d L) z b
    rw [zero_add, add_comm z b] at e
    have t := htri (0 : Torus d L) b (b + z)
    rw [e] at t
    unfold radius
    exact t
  · have e := htr b (b - z) (z - b)
    rw [show b + (z - b) = z by abel, show b - z + (z - b) = 0 by abel] at e
    have s := hsym z 0
    have t := htri (0 : Torus d L) b (b - z)
    rw [← e, s] at t
    unfold radius
    exact t

public theorem LCFormRadiusStep : Parisi.LCFormRadiusStepStatement := by
  unfold Parisi.LCFormRadiusStepStatement
  intro hpull hgeo
  unfold Parisi.LCFormPullStatement at hpull
  unfold Parisi.LCFormRadiusStatement
  intro d L F n R hF b c
  have hpv := fun (p : Torus d L → Torus d L) => (hpull (d := d) (L := L) F p).2.2
  obtain ⟨hadd, hsub⟩ := radius_facts hgeo d L
  refine ⟨?_, ?_, ?_⟩
  · refine hpv (fun z => b + z) n R (radius b + R) hF (fun z hz => ?_)
    have := hadd b z
    show radius (b + z) ≤ radius b + R
    omega
  · refine hpv (fun z => b - z) n R (radius b + R) hF (fun z hz => ?_)
    have := hsub b z
    show radius (b - z) ≤ radius b + R
    omega
  · refine hpv (Equiv.swap b c) n R (max R (max (radius b) (radius c))) hF ?_
    intro z hz
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact le_trans (le_max_right (radius b) (radius c)) (le_max_right R _)
    · exact le_trans (le_max_left (radius b) (radius c)) (le_max_right R _)
    · exact le_trans hz (le_max_left R _)

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormRadiusStep : Parisi.LCFormRadiusStepStatement :=
  Parisi.LocalChain.Proofs.LCFormRadiusStep
