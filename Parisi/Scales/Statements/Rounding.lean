module

public import Parisi.Scales.Statements.Growth

@[expose] public section
open Filter Topology
namespace Parisi

def scalesLinearTransferStatement : Prop :=
  ∀ u : Dim → ℝ, (∀ d, 0 < u d) →
    Tendsto (fun d : Dim => (d.val : ℝ) / u d) atTop (𝓝 0) →
      ∀ᶠ d : Dim in atTop, 2 * (d.val : ℝ) ≤ u d

def scalesLinearStatement : Prop :=
  ∀ᶠ d : Dim in atTop, 2 * (d.val : ℝ) ≤ scale d 1

def scalesAdditionStatement : Prop :=
  ∀ x y : ℝ, 3 ≤ x → 3 ≤ y → x + 2 ≤ x * y

def scalesCeilingStatement : Prop :=
  ∀ (n : ℕ) (x y : ℝ), 3 ≤ x → 2 * (n : ℝ) ≤ y →
    (n : ℝ) * ⌈x⌉₊ ≤ x * y

def scalesRoundingStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ d in atTop, 3 ≤ scale d a ∧
    scale d a + 2 ≤ scale d (a + 1) ∧
    (d.val : ℝ) * ⌈scale d a⌉₊ ≤ scale d (a + 1)

def scalesTailSidesStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ d in atTop, Nonempty (smallSides d a)

end Parisi
