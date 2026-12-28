module
public import Parisi.LocalChain.Statements.Forms

public section
namespace Parisi
open Contracts

theorem LCForms_of_leaves (h : LCFormLeavesStatement) (geo : GeometryStatement) :
    LCFormsStatement := by
  obtain ⟨bound, scaleF, addF, sites, sums, pull, moveF, radii, normF, proj, ws, wv, prod⟩ := h
  exact ⟨bound, scaleF, addF, sites, sums, pull, moveF pull, radii pull geo, normF bound scaleF,
    proj scaleF addF pull (moveF pull) (radii pull geo), ws scaleF, wv scaleF, prod sites sums⟩

end Parisi
