module
public import Parisi.CascadeMarking.Statements.Coordinates

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeMarking

theorem join_of_slots (geometry : SlotStatement) (coordinate : CoordinateStatement)
    (join : JoinAdapterStatement) : JoinStatement :=
  fun r T _ _ b μ P => join r T b μ P (coordinate r T μ (geometry r).1 (geometry r).2)

theorem readLeaf_of_edge (edge : EdgeStatement) : ReadLeafStatement := by
  intro r T _ b P p α
  funext i
  unfold readLeaf markedTree
  rw [noiseLeafMark_labeled, coords, edge, P.decode]
  rfl

theorem terminal_of_sweep (read : ReadLeafStatement) (roll : TerminalSweepStatement)
    (fill : SweepStatement) : TerminalStatement := by
  intro r T _ b μ X h P p α s
  rw [roll, read, fill, h.2.2.2.2.2]

end Parisi.CascadeMarking
