module
public import Parisi.Typical.Statements.Regression

@[expose] public section
noncomputable section
open MeasureTheory Topology
open scoped NNReal
namespace Parisi
open Local Typical

def TypicalInterpolateStatement : Prop :=
  ∀ (X : Type) [MetricSpace X],
    {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g}.SeparatesPointsStrongly

def TypicalLatticeStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X],
    {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g}.SeparatesPointsStrongly →
    Dense {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g}

def TypicalUpperDenseStatement : Prop :=
  ∀ n : ℕ, Dense {g : C(Upper n, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g}

def TypicalCharactersStatement : Prop :=
  ∀ p : Parameters, character p 0 = 1 ∧
    (∀ a b : ℝ, character p (a+b) = character p a * character p b) ∧
    (∀ a : ℝ, character p (-a) = star (character p a))

def TypicalSeparateStatement : Prop :=
  ∀ (p : Parameters) (x y : Signed), x ≠ y → ∃ ω : ℝ, character p ω x ≠ character p ω y

def TypicalStarSpanStatement : Prop :=
  ∀ u : ℝ → C(Signed, ℂ), u 0 = 1 → (∀ a b, u (a+b) = u a * u b) →
    (∀ a, u (-a) = star (u a)) →
    (StarAlgebra.adjoin ℂ (Set.range u)).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range u)

def TypicalStoneStatement : Prop :=
  ∀ u : ℝ → C(Signed, ℂ),
    (∀ x y : Signed, x ≠ y → ∃ ω : ℝ, u ω x ≠ u ω y) →
    (StarAlgebra.adjoin ℂ (Set.range u)).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range u) →
    Dense (Submodule.span ℂ (Set.range u) : Set C(Signed, ℂ))

def TypicalFourierDenseStatement : Prop :=
  ∀ p : Parameters, Dense (Submodule.span ℂ (Set.range (character p)) : Set C(Signed, ℂ))

def TypicalParamIntegralStatement : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (E : Type) [RCLike E] (P : Law Arr) (F : Y → Arr → E),
    Continuous (Function.uncurry F) →
    Continuous (fun y => ∫ R, F y R ∂P.toMeasure)

def TypicalUpperMapStatement : Prop :=
  ∀ n : ℕ, Continuous (upper n)

def TypicalMeanContStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ), Continuous (fun g : C(Upper n, ℝ) => upperMean P g)

def TypicalCenteredContStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ),
    Continuous (fun t : C(Upper n, ℝ) × C(Signed, ℂ) => centered P t.1 t.2)

def TypicalJointIntegralStatement : Prop :=
  TypicalParamIntegralStatement → TypicalUpperMapStatement → TypicalMeanContStatement →
    TypicalCenteredContStatement

def TypicalContrastLinearStatement : Prop :=
  ∀ (n : ℕ) (a : ℂ) (h k : C(Signed, ℂ)) (R : Arr),
    contrast n (a • h + k) R = a * contrast n h R + contrast n k R

def TypicalCenteredLinearStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ) (g : C(Upper n, ℝ)) (a : ℂ) (h k : C(Signed, ℂ)),
      centered P g (a • h + k) = a * centered P g h + centered P g k

def TypicalLinearIntegralStatement : Prop :=
  TypicalUpperMapStatement → TypicalContrastLinearStatement → TypicalCenteredLinearStatement

def TypicalExtendSpanStatement : Prop :=
  ∀ (u : ℝ → C(Signed, ℂ)) (B : C(Signed, ℂ) → ℂ),
    Dense (Submodule.span ℂ (Set.range u) : Set C(Signed, ℂ)) →
    Continuous B → (∀ (a : ℂ) (h k : C(Signed, ℂ)), B (a • h + k) = a * B h + B k) →
    (∀ ω, B (u ω) = 0) → ∀ h, B h = 0

def TypicalOldLimitStatement : Prop :=
  ∀ (p : Parameters) (P Q : Law Arr), tested p P Q → ∀ (n : ℕ), 2 ≤ n →
    ∀ g : C(Upper n, ℝ), upperMean P g = upperMean Q g ∧
      ∀ ω, centered Q g (character p ω) = 0

def TypicalAllTestsStatement : Prop :=
  ∀ (p : Parameters) (P Q : Law Arr), tested p P Q → ∀ (n : ℕ), 2 ≤ n →
    ∀ g : C(Upper n, ℝ), upperMean P g = upperMean Q g ∧
      ∀ h : C(Signed, ℂ), centered Q g h = 0

end Parisi
