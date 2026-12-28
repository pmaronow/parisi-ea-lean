module
public import Parisi.ScalarSmoothing.Statements.Terminal

namespace Parisi.ScalarSmoothing.Proofs

public theorem TerminalLip : Parisi.ScalarSmoothing.TerminalLipStatement := by
  unfold Parisi.ScalarSmoothing.TerminalLipStatement Parisi.Cascade.terminal
  exact SpinGlass.lipschitzWith_one_log_two_cosh

end Parisi.ScalarSmoothing.Proofs
