module
public import Parisi.SpinKernel.Statements.Kernels

namespace Parisi.SpinKernel.Proofs

open MeasureTheory

private lemma measurable_disorder_coord {d : Dim} {V : Type} (x : V) (j : Option (Axis d)) :
    Measurable fun ω : Disorder d V => ω x j :=
  (measurable_pi_apply j).comp (measurable_pi_apply x)

private lemma measurable_site_term {d : Dim} {L : Side} (p : Parameters)
    (σ : Spin (Torus d L)) (x : Torus d L) :
    Measurable fun ω : Disorder d (Torus d L) =>
      ω x none * sign (σ x) + coupling p d *
        ∑ i, ω x (some i) * sign (σ x) * sign (σ (x + axis i)) := by
  refine Measurable.add ?_ (Measurable.const_mul ?_ _)
  · exact (measurable_disorder_coord x none).mul_const _
  · refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact ((measurable_disorder_coord x (some i)).mul_const _).mul_const _

public theorem spinKernelEnergy : Parisi.spinKernelEnergyStatement := by
  unfold Parisi.spinKernelEnergyStatement
  intro p d L σ
  unfold Parisi.energy
  exact Finset.measurable_fun_sum _ fun x _ => measurable_site_term p σ x

end Parisi.SpinKernel.Proofs
