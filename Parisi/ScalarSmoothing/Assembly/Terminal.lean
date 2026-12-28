module
public import Parisi.ScalarSmoothing.Statements.Terminal

public section
namespace Parisi.ScalarSmoothing
open Cascade

theorem terminalFacts_of_adapter (agree : TiltAgreementStatement)
    (lip : TerminalLipStatement) (shift : TerminalAdapterStatement) : TerminalFactsStatement :=
  ⟨lip, by simp only [terminal, Real.cosh_zero, mul_one], shift agree lip⟩

theorem nestedShift_of_steps (lip : UnitLipStatement) (shift : TranslationStatement) :
    NestedShiftStatement := by
  intro steps
  induction steps with
  | nil => exact fun _ _ hf => ⟨hf, fun _ => rfl⟩
  | cons a rest ih =>
    intro valid f hf
    obtain ⟨ha, hs⟩ := valid a List.mem_cons_self
    obtain ⟨hrest, eq⟩ := ih (fun b hb => valid b (List.mem_cons_of_mem a hb)) f hf
    refine ⟨lip _ ha _ hs _ hrest, ?_⟩
    intro c
    rw [List.foldr_cons, eq c, List.foldr_cons]
    exact funext (shift _ ha _ hs _ hrest c)

theorem topContribution_of_nested (facts : TerminalFactsStatement) (nested : NestedShiftStatement) :
    TopContributionStatement := by
  intro steps valid s hs
  rw [funext (facts.2.2 s hs)]
  exact (nested steps valid terminal facts.1).2 (s / 2)

end Parisi.ScalarSmoothing
