module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory

public theorem BranchBlocks : Parisi.BranchBlocksStatement := by
  intro I J _ _
  show MeasurePreserving (fun z : I ⊕ J → ℝ => (fun i => z (.inl i), fun j => z (.inr j)))
      (Measure.infinitePi fun _ : I ⊕ J => gaussianReal 0 1)
      ((Measure.infinitePi fun _ : I => gaussianReal 0 1).prod
        (Measure.infinitePi fun _ : J => gaussianReal 0 1))
  rw [Measure.infinitePi_eq_pi (fun _ : I ⊕ J => gaussianReal 0 1),
    Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1),
    Measure.infinitePi_eq_pi (fun _ : J => gaussianReal 0 1)]
  exact measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => gaussianReal 0 1)

end Parisi.Branch.Proofs
