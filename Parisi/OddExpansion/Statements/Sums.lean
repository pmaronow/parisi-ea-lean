module
public import Parisi.OddExpansion.Statements.Components

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def oeFoldStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Y : Type) (l : List (ℝ × Component d L))
    (Good : ℝ → Expansion d L → Prop) (f : Component d L → Y → ℝ)
    (val : Expansion d L → Y → ℝ) (err : Y → ℝ),
    Good 0 (oeZero d L) → (∀ y, val (oeZero d L) y = 0) →
    (∀ (a q : ℝ) (E G : Expansion d L), Good 1 E → Good q G →
      Good (|a|+q) (oeBlend a 1 E G) ∧
      ∀ y, val (oeBlend a 1 E G) y = a * val E y + val G y) →
    (∀ z ∈ l, ∃ E, Good 1 E ∧ ∀ y, |f z.2 y - val E y| ≤ err y) →
    ∃ G, Good (mass l) G ∧ ∀ y,
      |evalList l (fun u => f u y) - val G y| ≤ mass l * err y

def oeFreeSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (C : ℝ) (N : Node d L) (r : Torus d L)
    (m n v R : ℕ) (l : List (ℝ × Component d L)),
    (∀ z ∈ l, oeFreeOne p C N r m n v R z.2) →
    ∃ E, oePack C (mass l) E N r m n v R ∧ ∀ (i : System) (F : Field d L), FieldFirst n F →
      |evalList l (fun u => (oeNode N u).eval p i F) - E.regular p i F| ≤
        mass l * oeFreeRate p C i F (len N.chain) m n v R

def oePinSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L →
    ∀ (C S T : ℝ) (N : Node d L) (r : Torus d L) (m n v R : ℕ)
      (B : Finset (Torus d L)) (F : Form d L) (l : List (ℝ × Component d L)),
    (∀ z ∈ l, oePinOne p C S T N r m n v R B F z.2) →
    ∃ E, oePack C (mass l) E N r m n v R ∧ oeExtra C (mass l) E N r m n v R B.card ∧
      ∀ i, |evalList l (fun u => (oeNode N u).pin p i B F) - E.pinnedAt p i B F| ≤
        mass l * oePinRate p S T d L i m

def oeFreeStepStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c : ℝ), 0 < c →
    4 ≤ Real.log d.val → SpectrumFacts d L → auxFacts p d L → decomposeOdd d L →
    chainFacts d L → (∀ i, highFacts p i d L) → shortFacts p d L → taylorFacts p c d L →
    oneStep p (oeCost c) d L

def oePinStepStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c S T : ℝ) (A : ℕ),
    0 < c → 0 < S → 0 < T → 4 ≤ Real.log d.val → SpectrumFacts d L →
    auxFacts p d L → decomposeOdd d L → shortPinFacts p S A d L → taylorPinFacts p c T A d L →
    oneStepPin p (oeCost c) (oeExponent A S T) A d L

end Parisi
