module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

public theorem oeExchange : Parisi.oeExchangeStatement := by
  intro P X U V Y a b z ha hb hz
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hz' := abs_le.mp hz
  rw [abs_le]
  constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2, hz'.1, hz'.2]

end Parisi.OddExpansion.Proofs
