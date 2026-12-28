module
public import Parisi.PinnedPairing.Statements.Summation

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def ppLocalStatement : Prop :=
  ∀ (p : Parameters) (A : ℕ) (C H C₀ D : ℝ) (d : Dim) (L : Side),
    0 < C → 0 < H → 0 < C₀ → 0 < D → ppGeometry d L → auxFacts p d L →
    SpectrumFacts d L → chainFacts d L → (∀ i, highFacts p i d L) →
    moments p H d L → iterTest p C d L →
    (∀ m b n v R, extended d A m b n v R → momentRange d m ∧
      ((v+b:ℕ):ℝ) ≤ Real.rpow d.val (1/8:ℝ) ∧ Real.sqrt (rho d L) ≤ ppFloor d m) →
    (∀ (i : System) (B : Finset (Torus d L)), pinLaw p C₀ i B) →
    (∀ (i : System) (B : Finset (Torus d L)) (m n : ℕ),
      regime d (ppLarge A C) m B.card n → pinSumFacts p C₀ D i B (ppLarge A C) m n) →
    pairingBound p (ppTotal A (ppExponent A C H) D) A d L

end Parisi
