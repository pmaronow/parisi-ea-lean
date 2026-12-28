module
public import Parisi.ShiftedFields.Statements.Product
public import Parisi.Vendor.TV.StatLean.Minimaxity.ForMathlib.KLDivergence

namespace Parisi.ShiftedFields.Proofs

public theorem sfKLBinary : Parisi.sfKLBinaryStatement := by
  intro I _ w v a b
  exact StatLean.Minimaxity.klDiv_prod_eq_add (sfFields w) (sfFields v) (sfNormal a) (sfNormal b)

end Parisi.ShiftedFields.Proofs
