module
public import Parisi.WindowTransfer.Statements.Bound

namespace Parisi.WindowTransfer.Proofs

public theorem WTReadout : Parisi.WTReadoutStatement := by
  unfold Parisi.WTReadoutStatement
  intro k n p d L A x f μ h
  refine ⟨?_, ?_, ?_⟩
  · rw [h (Parisi.wtRead n Fin.succ f)]
    congr 1
  · rw [h (Parisi.wtRead n (fun _ => (0 : Fin (k+1))) f)]
    congr 1
  · intro s
    rw [h (Parisi.wtSqTest s)]
    unfold Parisi.Main.centerError
    congr 1

end Parisi.WindowTransfer.Proofs
