module
public import Parisi.AuxPath.Statements.Levels

public section
namespace Parisi

theorem auxPathLevels_of_leaves
    (move : auxPathMoveStatement) (line : auxPathLineStatement) (basis : auxPathBasisStatement)
    (ids : auxPathLevelIDsStatement) (var : auxPathVarianceFormStatement)
    (form : auxPathLevelFormStatement) (compl : auxPathComplementStatement)
    (trace : auxPathTraceBoundStatement) : auxPathLevelsStatement := by
  intro p d L hs hp hd
  have hi := ids move line basis p d L hd
  refine ⟨hi, ?_⟩
  intro k hk z
  obtain ⟨hg, hq, hdiag⟩ := form var p d L hs hi k hk z
  exact ⟨hg, hq, trace compl d L hp _ (fun v => (hq v).1) hdiag⟩

end Parisi
