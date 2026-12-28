module
public import Parisi.ScalarSmoothing.Statements.Terminal
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT002.Main

namespace Parisi.ScalarSmoothing.Proofs

private theorem terminal_tilt_one_eq (s : ℝ) (hs : 0 ≤ s) (h : ℝ) :
    SpinGlass.scalarGaussianTilt 1 s.toNNReal Parisi.Cascade.terminal h =
      Parisi.Cascade.terminal h + s / 2 := by
  have hT := SpinGlass.W.WIT002.scalarGaussianTilt_one_terminal s.toNNReal h
  rw [Real.coe_toNNReal s hs] at hT
  exact hT

public theorem TerminalAdapter : Parisi.ScalarSmoothing.TerminalAdapterStatement := by
  intro hagree hlip s hs h
  rw [hagree 1 ⟨zero_le_one, le_rfl⟩ s hs Parisi.Cascade.terminal hlip]
  exact terminal_tilt_one_eq s hs h

end Parisi.ScalarSmoothing.Proofs
