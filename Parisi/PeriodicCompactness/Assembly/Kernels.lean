module
public import Parisi.PeriodicCompactness.Statements.Kernels

public section
open Filter Topology
namespace Parisi
open Contracts

theorem pcLocalKernel_of_representatives : pcLocalKernelStatement := by
  intro d z
  filter_upwards [SpinGlass.eventually_fits z] with n hn
  exact congrArg (pcK d) (SpinGlass.shortestRepresentative_residue hn)

theorem pcAdmissible_of_kernels (hGeom : GeometryStatement)
    (hSide : pcSideKernelStatement) (hMass : pcKernelMassStatement)
    (hLocal : pcLocalKernelStatement) (hTail : pcTailZeroStatement) :
    pcAdmissibleStatement := by
  intro d
  refine ⟨?_, fun z => tendsto_const_nhds.congr' (EventuallyEq.symm (hLocal d z)), ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hSide d k]
    exact hMass hGeom d (pcSide k)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with R hR
    simp only [hTail d R hR, limsup_const]

end Parisi
