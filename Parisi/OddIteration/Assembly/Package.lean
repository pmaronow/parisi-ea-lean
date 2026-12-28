module
public import Parisi.OddIteration.Assembly.Limits
public import Parisi.Packages.Interface
import Mathlib.Tactic.Positivity

public section
namespace Parisi
open Contracts

theorem oddIterationPackage_of_limits (free : oiFreeLimitStatement)
    (pins : oiPinLimitStatement) : OddIterationPackageStatement := by
  intro expansion chain series aux _scales p
  obtain ⟨C, hC, step, pin⟩ := expansion p
  refine ⟨oiFreeExp C, 60, ?_, Nat.succ_le_succ (Nat.zero_le 59), free chain aux p C hC step, ?_⟩
  · unfold oiFreeExp
    positivity
  · intro A hA
    exact pins chain aux series p C A hC hA (pin (A+100) (hA.trans (Nat.le_add_right _ _)))

end Parisi
