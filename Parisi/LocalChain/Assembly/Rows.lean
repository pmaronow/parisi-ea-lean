module
public import Parisi.LocalChain.Statements.Rows

public section
namespace Parisi
open Contracts

theorem LCRows_of_leaves (h : LCRowsLeavesStatement) (f : LCFormsStatement)
    (k : LCKernelStatement) (geo : GeometryStatement) (tp : TorusProfileStatement) :
    LCRowsStatement := by
  obtain ⟨site, phi, cancel, budget, signC, transport, value, formB⟩ := h
  obtain ⟨_, scaleF, addF, _, _, _, _, _, _, _, sites, sums, _⟩ := f
  intro d L s a b n ha hb
  obtain ⟨massB, radiusB⟩ := budget cancel k geo tp s
  obtain ⟨valid, massF⟩ := formB site sites sums s a b n ha hb massB radiusB
  exact ⟨phi site addF scaleF geo s a b n ha hb, valid, rfl, massF,
    value site sums k transport signC s a b⟩

end Parisi
