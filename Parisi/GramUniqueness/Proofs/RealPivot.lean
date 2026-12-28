module
public import Parisi.GramUniqueness.Statements.Uniqueness
public import Parisi.GramDuplication.Assembly.Pivot
public import Parisi.GramDuplication.Proofs.ZeroEvent
public import Parisi.GramDuplication.Proofs.RotateEvent
public import Parisi.GramDuplication.Proofs.SwapSum

namespace Parisi.GramUniqueness.Proofs

public theorem RealPivot : Parisi.GramUniqueness.RealPivotStatement := by
  intro P hP hgg
  exact Parisi.GramDuplication.pivot_of_entry
    (Parisi.GramDuplication.entry_of_events Parisi.GramDuplication.Proofs.ZeroEvent
      Parisi.GramDuplication.Proofs.RotateEvent Parisi.GramDuplication.Proofs.SwapSum) P hP hgg

end Parisi.GramUniqueness.Proofs
