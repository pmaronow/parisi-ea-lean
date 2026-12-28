module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private theorem relabel_core {n : ℕ} (x : Site n)
    (hbij : Function.Bijective x.changeTuple)
    (hmass : ∀ (z : x.Z) (u : Fin n → Spin x.D.V),
      mass (bw (x.energy (x.turn z))) (x.changeTuple u) = mass (bw (x.energy z)) u)
    (hfl : x.flipped) (hpos : x.posLaw) (k : ℝ → ℝ) (z : x.Z) :
    cavg (mass (n := n) (bw (x.energy z))) (fun u => x.test k z (pad u)) =
      x.splitTest k (x.parts z) + x.splitTest k (x.parts (x.turn z)) := by
  have h1 : cavg (mass (n := n) (bw (x.energy z))) (fun u => x.test k z (pad u)) =
      cavg (mass (n := n) (bw (x.energy z))) (x.posPart k z) +
      cavg (mass (n := n) (bw (x.energy z))) (fun u => x.posPart k (x.turn z) (x.changeTuple u)) := by
    unfold cavg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only
    rw [hfl k z u, mul_add]
  have h2 : cavg (mass (n := n) (bw (x.energy z))) (fun u => x.posPart k (x.turn z) (x.changeTuple u)) =
      cavg (mass (n := n) (bw (x.energy (x.turn z)))) (x.posPart k (x.turn z)) := by
    unfold cavg
    calc ∑ u, ((mass (n := n) (bw (x.energy z)) u : ℝ) : ℂ) * x.posPart k (x.turn z) (x.changeTuple u)
        = ∑ u, ((mass (n := n) (bw (x.energy (x.turn z))) (x.changeTuple u) : ℝ) : ℂ) *
            x.posPart k (x.turn z) (x.changeTuple u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hmass z u]
      _ = ∑ v, ((mass (n := n) (bw (x.energy (x.turn z))) v : ℝ) : ℂ) * x.posPart k (x.turn z) v :=
          Equiv.sum_comp (Equiv.ofBijective x.changeTuple hbij)
            (fun v => ((mass (n := n) (bw (x.energy (x.turn z))) v : ℝ) : ℂ) * x.posPart k (x.turn z) v)
  rw [h1, h2, hpos k z, hpos k (x.turn z)]

public theorem BranchRelabel : Parisi.BranchRelabelStatement := by
  unfold Parisi.BranchRelabelStatement
  intro n x hflip hfl hpos k z
  obtain ⟨hbij, -, hmass⟩ := hflip
  exact relabel_core x hbij hmass hfl hpos k z

end Parisi.Branch.Proofs
