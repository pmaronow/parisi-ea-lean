module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

public theorem LCMulCov : Parisi.LCMulCovStatement := by
  intro d L A B C D e hA hB x y
  show ∑ z, A x z * B z y = ∑ z, C (e x) z * D z (e y)
  calc ∑ z, A x z * B z y
      = ∑ w, C (e x) (e w) * D (e w) (e y) :=
        Finset.sum_congr rfl fun w _ => by rw [hA, hB]
    _ = ∑ z, C (e x) z * D z (e y) :=
        Equiv.sum_comp e (fun z => C (e x) z * D z (e y))

end Parisi.LocalChain.Proofs

public theorem Parisi.LCMulCov : Parisi.LCMulCovStatement := Parisi.LocalChain.Proofs.LCMulCov
