module
public import Parisi.Length.Statements.Distance
public import Parisi.Main.Data

@[expose] public section
open Filter
namespace Parisi
open Parisi.Main

def lengthStrictStatement : Prop :=
  ∀ (p : Parameters), 0 < variance p → ∀ (a : ℝ) (d : Dim),
    InfinitePairControl p a (variance p / 12) d →
    ∀ (P : Periodic p d) (z : Lattice d), Near latticeDist (scale d a) 0 z →
      variance p / 6 < corrSq (infinite P) 0 z

def lengthThresholdStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d) (R : ℝ),
    ((R : WithTop ℝ) < ((xi P).map Nat.cast : WithTop ℝ)) ↔
      ∀ z : Lattice d, Near latticeDist R 0 z → variance p / 6 < corrSq (infinite P) 0 z

def lengthScaleBoundStatement : Prop :=
  ∀ (p : Parameters), 0 < variance p → ∀ (a : ℝ) (d : Dim),
    InfinitePairControl p a (variance p / 12) d →
    ∀ P : Periodic p d, (scale d a : ℝ) < ((xi P).map Nat.cast : WithTop ℝ)

def lengthLimitIffStatement : Prop :=
  ∀ (p : Parameters) (P : ∀ d, Periodic p d),
    (∀ a : ℝ, 0 < a → ∀ᶠ d in atTop,
      (scale d a : ℝ) < ((xi (P d)).map Nat.cast : WithTop ℝ)) ↔
    (∀ b : ℝ, ∀ᶠ d in atTop, (b : WithTop ℝ) < logRatio (P d))

end Parisi
