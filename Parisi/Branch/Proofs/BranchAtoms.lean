module
public import Parisi.Branch.Statements.Site

namespace Parisi.Branch.Proofs

open MeasureTheory

private theorem singleton_real {V : Type} [Fintype V] [DecidableEq V]
    (hK : Parisi.Contracts.SpinKernelStatement) (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    (Parisi.boltzmann H).toMeasure.real {σ} = Parisi.Branch.bw H σ := by
  unfold Parisi.Contracts.SpinKernelStatement at hK
  exact (hK.1 V H).2.2.1 σ

public theorem BranchAtoms : Parisi.BranchAtomsStatement := by
  intro hK V _ _ H k u
  have hs : ∀ σ : Parisi.Spin V,
      (Parisi.boltzmann H).toMeasure.real {σ} = Parisi.Branch.bw H σ :=
    singleton_real hK H
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [Parisi.Branch.mass]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact hs (u j)

end Parisi.Branch.Proofs
