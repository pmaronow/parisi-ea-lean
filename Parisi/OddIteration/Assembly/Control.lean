module
public import Parisi.OddIteration.Statements.Control

public section
namespace Parisi

theorem oiControl_of_leaves (hr : oiRankStatement) (hw : oiResetStatement)
    (ht : oiStopStatement) (hd : oiScalarsStatement) : oiControlStatement :=
  ⟨hr, hw, ht, hd⟩

end Parisi
