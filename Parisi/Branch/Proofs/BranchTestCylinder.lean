module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

open Parisi Parisi.Local Parisi.Branch

public theorem BranchTestCylinder : Parisi.BranchTestCylinderStatement := by
  intro n x hx k z
  unfold isBlockTest at hx ⊢
  intro σ τ hστ
  have h0 : σ 0 = τ 0 := hστ 0 (by have := x.d.hn; omega)
  have hF : readOff x.d.F (weighted (x.D.K x.i) σ) = readOff x.d.F (weighted (x.D.K x.i) τ) :=
    hx σ τ hστ
  show factorTerm x.d.p x.D.K x.i x.d.F (wave k x.d.ω) z σ =
    factorTerm x.d.p x.D.K x.i x.d.F (wave k x.d.ω) z τ
  unfold factorTerm
  rw [hF, h0]

end Parisi.Branch.Proofs
