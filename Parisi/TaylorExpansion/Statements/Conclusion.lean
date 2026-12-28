module
public import Parisi.TaylorExpansion.Statements.Absorption
public import Parisi.TaylorExpansion.Statements.Errors
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts Filter

def TayTailChangeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c C : ℝ) (i : System) (F : Field d L)
    (m n j R : ℕ), 0 < c → c ≤ C → 1 ≤ n → FieldFirst n F →
    0 ≤ tailSize p c i F m n j R → tailSize p c i F m n j R ≤ tailSize p C i F m n j R

def TayPinChangeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (D H J a : ℝ) (i : System) (m : ℕ),
    D ≤ J → H ≤ J → a ≤ budget d H m → 4 ≤ m →
    budget d D m * eta d * hMoment p d L i m + a * Real.sqrt (rho d L) ≤
      budget d J m * (eta d * hMoment p d L i m + Real.sqrt (rho d L))

def tayPrice (C D J : ℝ) (A : ℕ) : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m b n : ℕ),
    regime d A m b n →
    budget d D m * eta d * hMoment p d L i m +
      b * wordCost C n m * Real.sqrt (rho d L) ≤
        budget d J m * (eta d * hMoment p d L i m + Real.sqrt (rho d L))

def TayPriceStatement : Prop :=
  ∀ (C D : ℝ) (A : ℕ), 1 ≤ C → 0 < D → 1 ≤ A → ∃ J : ℝ, 0 < J ∧ tayPrice C D J A

def TayMassChangeStatement : Prop :=
  ∀ (X C : ℝ), 1 ≤ X → 8*X ≤ C → ∀ (d : Dim) (L : Side) (E : Expansion d L)
    (N : Node d L) (r : Torus d L) (m n R : ℕ), taylorOK X E N r m n R →
      taylorOK C E N r m n R ∧ wordCost (8*X) n m ≤ wordCost C n m

def taySeed (p : Parameters) (X : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
    ∃ (E : Expansion d L) (P : Form d L) (W : TayWords),
      taylorOK X E N (b+b+s) m n R ∧ tayLocal X n m R P ∧
      (∀ σ y, P.value σ y = tayPoly W (y+b) s σ) ∧
      tayOutput E = taySumAt N P ∧ tayEndpoint p d L n m W

def tayPrepared (p : Parameters) (X : ℝ) (d : Dim) (L : Side) : Prop :=
  taySeed p X d L ∧ tayEvaluates p d L ∧ tayFreeError p d L ∧ tayPinError p d L ∧
  chainFacts d L ∧ tayForms d L ∧ taySlots d L

def TayPreparedStatement : Prop :=
  ExchangeScoreStatement → PinSeriesStatement → LocalChainStatement → AuxKernelStatement →
  TorusSpectrumStatement → GeometryStatement →
    ∀ p : Parameters, ∃ X : ℝ, 1 ≤ X ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side, tayPrepared p X d L

def TayFreeFactsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c C X : ℝ),
    0 < c → c ≤ C → 1 ≤ X → 8*X ≤ C → tayPrepared p X d L →
    (∀ i, oddTail p c d L i) → taylorFacts p C d L

def TayPinnedFactsStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (C X D J : ℝ) (A : ℕ),
    1 ≤ X → 8*X ≤ C → tayPrice (8*X) D J A → tayPrepared p X d L →
    (∀ i, pinnedTail p D A d L i) → taylorPinFacts p C J A d L

end Parisi
