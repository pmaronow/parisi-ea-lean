module
public import Parisi.SpinKernel.Statements.Finite
public import Parisi.SpinKernel.Statements.Kernels
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

public section
open MeasureTheory

namespace Parisi

theorem spinKernelPartitionMeas : spinKernelPartitionMeasStatement := by
  intro V Ω _ _ _ H hH
  unfold partition
  exact Finset.measurable_fun_sum Finset.univ fun σ _ => (hH σ).exp

theorem spinKernelMap : spinKernelMapStatement := by
  intro X Y _ _ j hj
  have h : Measurable (fun G : Law X => G.toMeasure) := measurable_subtype_coe
  exact ((Measure.measurable_map j hj).comp h).subtype_mk

theorem spinKernelPull : spinKernelPullStatement := by
  intro I J X _ f
  exact measurable_pi_iff.mpr (fun i => measurable_pi_apply (f i))

theorem spinKernelRealized_of_mass (hm : spinKernelMassStatement)
    (hz : spinKernelPartitionMeasStatement) (hl : spinKernelLawMeasStatement) :
    spinKernelRealizedStatement := by
  intro V Ω _ _ _ K hK
  refine hl _ Ω K.realized ?_
  intro σ
  simp only [SpinKernel.realized, hm V]
  exact (hK σ).exp.div (hz V Ω K.hamiltonian hK)

theorem spinKernelMeas_of_pin (hr : spinKernelRealizedStatement) (hp : spinKernelPinStatement)
    (hmap : spinKernelMapStatement) : spinKernelMeasStatement := by
  intro V Ω _ _ _ K hK
  refine ⟨hr V Ω K hK, ?_⟩
  intro B
  let j := joinFixed B (fun _ => true)
  have hf := hr _ Ω (K.fix B (fun _ => true)) (fun τ => hK (j τ))
  have heq : K.conditionPlus B =
      (fun ω => ((K.fix B (fun _ => true)).realized ω).map j) :=
    funext fun ω => (hp V (K.hamiltonian ω) B).2.2
  rw [heq]
  exact (hmap _ _ j (measurable_of_finite j)).comp hf

theorem spinKernelGibbs_of_energy (hr : spinKernelRealizedStatement)
    (he : spinKernelEnergyStatement) : spinKernelGibbsStatement := by
  intro p d L
  exact hr (Torus d L) (Disorder d (Torus d L)) ⟨energy p⟩ (he p d L)

theorem spinKernelPeriodic_of_gibbs (hg : spinKernelGibbsStatement)
    (hmap : spinKernelMapStatement) (hpull : spinKernelPullStatement) :
    spinKernelPeriodicStatement := by
  intro p d L
  have hω := hpull (Lattice d) (Torus d L) (Option (Axis d) → ℝ) (reduceSide L)
  have hσ := hpull (Lattice d) (Torus d L) Bool (reduceSide L)
  exact ⟨hg p d L, hω.prodMk ((hmap _ _ _ hσ).comp (hg p d L))⟩

end Parisi
