module
public import Parisi.ScalarSmoothing.Statements.Kernel
public import Parisi.Cascade.Data

@[expose] public section
open Set
namespace Parisi.ScalarSmoothing
open Cascade

def TerminalLipStatement : Prop :=
  LipschitzWith 1 terminal

def TerminalShiftStatement : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ h, smooth 1 s terminal h = terminal h + s / 2

def TerminalAdapterStatement : Prop :=
  TiltAgreementStatement → TerminalLipStatement → TerminalShiftStatement

def TerminalFactsStatement : Prop :=
  TerminalLipStatement ∧ terminal 0 = Real.log 2 ∧ TerminalShiftStatement

def NestedShiftStatement : Prop :=
  ∀ steps : List (ℝ × ℝ), (∀ a ∈ steps, a.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ a.2) →
    ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      LipschitzWith 1 (steps.foldr (fun a g => smooth a.1 a.2 g) f) ∧
      ∀ c : ℝ, steps.foldr (fun a g => smooth a.1 a.2 g) (fun x => f x + c) =
        fun h => steps.foldr (fun a g => smooth a.1 a.2 g) f h + c

def TopContributionStatement : Prop :=
  ∀ steps : List (ℝ × ℝ), (∀ a ∈ steps, a.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ a.2) →
    ∀ s : ℝ, 0 ≤ s →
      steps.foldr (fun a g => smooth a.1 a.2 g) (smooth 1 s terminal) =
        fun h => steps.foldr (fun a g => smooth a.1 a.2 g) terminal h + s / 2

end Parisi.ScalarSmoothing
