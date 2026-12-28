module
public import Parisi.GuerraFinite.Statements.Corrections
public import Mathlib.Data.List.OfFn

namespace Parisi.GuerraFinite.Proofs

public theorem GFListGrid : Parisi.GFListGridStatement := by
  intro hRec p ν r q hgrid
  have hExt : Parisi.ExtendsRecursion p (Parisi.phi p) := (hRec.1 p).1
  have hpw : (List.ofFn q).Pairwise (· < ·) :=
    List.pairwise_ofFn.2 fun _ _ hij => hgrid.1 hij
  have hmem : ∀ᵐ x ∂ν.toMeasure, x ∈ List.ofFn q := by
    filter_upwards [hgrid.2.2] with x hx
    exact (List.mem_ofFn' q x).2 hx
  exact hExt.2 ν (List.ofFn q) hpw hmem

end Parisi.GuerraFinite.Proofs
