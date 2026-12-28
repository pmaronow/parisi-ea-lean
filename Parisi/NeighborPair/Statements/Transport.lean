module
public import Parisi.NeighborPair.Statements.Counting
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Main

def npPairTest {d : Dim} {L : Side} (x z : Torus d L) (c : Pattern) : Spatial.Test d L :=
  fun σ => u σ 0 1 x * u σ c.labels.1 c.labels.2 z

def npPairEligibleStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x z : Torus d L) (c : Pattern),
    Spatial.First 4 (npPairTest x z c) ∧ Spatial.UnitTest (npPairTest x z c)

def npSwapPairStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (s t : Torus d L), torusDist s t = 1 →
    ∀ (x z : Torus d L) (c : Pattern),
      |mixed (finite p d L) x z c -
        mixed (finite p d L) (Equiv.swap s t x) (Equiv.swap s t z) c| ≤ C / Real.sqrt d.val

def npGoodMoveStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (x z : V) (A B : Finset V) (w : V × V)
      (M : V → V → ℝ) (r : ℝ),
    x ≠ z → w ∈ A ×ˢ B → w ∉ npBad x z A B →
    (∀ a ∈ A, ∀ s t, |M s t - M (Equiv.swap x a s) (Equiv.swap x a t)| ≤ r) →
    (∀ b ∈ B, ∀ s t, |M s t - M (Equiv.swap z b s) (Equiv.swap z b t)| ≤ r) →
    |M x z - M w.1 w.2| ≤ r + r

def npTwoSwapStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (x z : Torus d L), x ≠ z → ∀ (c : Pattern),
      ∀ w ∈ (neighbors x).val ×ˢ (neighbors z).val,
        w ∉ npBad x z (neighbors x).val (neighbors z).val →
        |mixed (finite p d L) x z c - mixed (finite p d L) w.1 w.2 c| ≤
          C / Real.sqrt d.val + C / Real.sqrt d.val

end Parisi
