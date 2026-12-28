module
public import Parisi.SpinKernel.Statements.Profile

namespace Parisi.SpinKernel.Proofs

private theorem abs_sign_eq_one_aux (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem abs_edgeSign_eq_one_aux {V : Type} (σ : Parisi.Spin V) (e : Parisi.Edge V) :
    |Parisi.edgeSign σ e| = 1 := by
  unfold Parisi.edgeSign
  generalize e.val = s
  refine Sym2.inductionOn s (fun i j => ?_)
  show |Parisi.sign (σ i) * Parisi.sign (σ j)| = 1
  rw [abs_mul, abs_sign_eq_one_aux, abs_sign_eq_one_aux, mul_one]

public theorem spinKernelFeature : Parisi.spinKernelFeatureStatement := by
  unfold Parisi.spinKernelFeatureStatement
  intro V σ e
  rcases e with i | e
  · exact abs_sign_eq_one_aux (σ i)
  · exact abs_edgeSign_eq_one_aux σ e

end Parisi.SpinKernel.Proofs
