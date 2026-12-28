module
public import Parisi.Quenched.Statements.Transfer

namespace Parisi

private theorem quenchedArrayTest_continuous {k n : ℕ} (j : Fin n → Fin k)
    (f : Fin n → C(Signed, ℝ)) :
    Continuous (quenchedArrayTest j f) := by
  unfold quenchedArrayTest
  refine continuous_finsetProd _ (fun m _ => ?_)
  exact (f m).continuous.comp
    ((continuous_apply (2 * m.val + 1)).comp
      ((continuous_apply (2 * m.val)).comp (continuous_apply (j m))))

public theorem QuenchedArrayTest : QuenchedArrayTestStatement := by
  intro k n j f
  exact quenchedArrayTest_continuous j f

end Parisi

namespace Parisi.Quenched.Proofs

public theorem QuenchedArrayTest : Parisi.QuenchedArrayTestStatement :=
  Parisi.QuenchedArrayTest

end Parisi.Quenched.Proofs
