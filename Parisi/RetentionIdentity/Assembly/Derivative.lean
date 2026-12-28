module
public import Parisi.RetentionIdentity.Statements.Derivative

@[expose] public section
namespace Parisi
open Local

theorem riDerivative_of_leaves (add : riAdditionStatement) (sc : riScaleDerivativeStatement)
    (prod : riProductSumStatement) (neg : riNegativeScaleStatement) : riDerivativeStatement := by
  intro p V _ _ _ K hK a ha
  refine (prod add.1 sc p V K hK a ha.1).congr_deriv ?_
  rw [add.2 p V K hK a ha.1]
  exact neg V a ha.1 (fun s => atField p (barI p (retained K a s)))
    (fun s => correction p (retained K a s))

end Parisi
