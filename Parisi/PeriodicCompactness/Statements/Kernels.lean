module
public import Parisi.Core.Interface
public import Parisi.Vendor.Spin.SpinGlassOrder.Truncation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Parisi
open Contracts

def pcSide (n : ℕ) : Side := ⟨n + 3, Nat.le_add_left 3 n⟩

def pcK (d : Dim) (z : Lattice d) : ℝ :=
  if latticeDist z 0 = 1 then (2 * (d.val : ℝ))⁻¹ else 0

def pcB (d : Dim) (n : ℕ) (z : SpinGlass.Torus d.val n) : ℝ :=
  pcK d (SpinGlass.shortestRepresentative z)

def pcSideKernelStatement : Prop :=
  ∀ (d : Dim) (n : ℕ), pcB d (n + 1) = torusK d (pcSide n) 0

def pcKernelMassStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), SpinGlass.IsKernel (torusK d L 0)

def pcLocalKernelStatement : Prop :=
  ∀ (d : Dim) (z : Lattice d), ∀ᶠ n in atTop,
    pcB d n (SpinGlass.residue n z) = pcK d z

def pcTailZeroStatement : Prop :=
  ∀ (d : Dim) (R : ℕ), 1 ≤ R → ∀ n, SpinGlass.torusSqrtTail (pcB d n) R = 0

def pcAdmissibleStatement : Prop :=
  ∀ d : Dim, SpinGlass.IsAdmissible (pcK d) (pcB d)

end Parisi
