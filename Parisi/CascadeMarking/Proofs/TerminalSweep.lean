module
public import Parisi.CascadeMarking.Statements.Coordinates

namespace Parisi.CascadeMarking.Proofs

open OAI.IsingPerceptron

private theorem terminalSweep_aux (T S : Type) (r : ℕ) :
    ∀ (V : ℕ → S → ℝ) (u : ℕ → S × T → S) (s : S) (v : NoiseLeaf T r),
      noiseLeafTerminal r V u s v = V r (sweep r u s (noiseLeafMark r v)) := by
  induction r with
  | zero =>
    intro V u s v
    rfl
  | succ n ih =>
    intro V u s v
    have hhead : noiseLeafMark (n+1) v 0 = v.2.1 := Fin.cases_zero
    have htail : Fin.tail (noiseLeafMark (n+1) v) = noiseLeafMark n v.2.2 := by
      funext j
      show Fin.cases v.2.1 (noiseLeafMark n v.2.2) j.succ = noiseLeafMark n v.2.2 j
      rw [Fin.cases_succ]
    show noiseLeafTerminal n (fun i => V (i+1)) (fun i => u (i+1)) (u 0 (s, v.2.1)) v.2.2 = _
    rw [ih (fun i => V (i+1)) (fun i => u (i+1)) (u 0 (s, v.2.1)) v.2.2]
    show V (n+1) (sweep n (fun i => u (i+1)) (u 0 (s, v.2.1)) (noiseLeafMark n v.2.2))
      = V (n+1) (sweep n (fun i => u (i+1)) (u 0 (s, noiseLeafMark (n+1) v 0))
          (Fin.tail (noiseLeafMark (n+1) v)))
    rw [hhead, htail]

public theorem TerminalSweep : Parisi.CascadeMarking.TerminalSweepStatement := by
  unfold Parisi.CascadeMarking.TerminalSweepStatement
  intro r T S V u s v
  exact terminalSweep_aux T S r V u s v

end Parisi.CascadeMarking.Proofs
