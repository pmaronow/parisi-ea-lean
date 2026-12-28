module
public import Parisi.PinSeries.Statements.Common
public import Parisi.Core.Interface
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Contracts Spatial

variable {d : Dim} {L : Side}

def PsDScoreFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (n : ℕ) (U : Test d L),
    First n U → First (n+2) (fun σ => U σ * score n x s σ)

def PsDEraseStatement : Prop :=
  ∀ (d : Dim) (L : Side) (K : Mat d L) (v : Vec d L) (x y : Torus d L),
    (∀ z, 0 ≤ K x z) → (∑ z, K x z) = 1 → (∀ z, |v z| ≤ 1) →
    |act K v x - K x y * v y| ≤ 1

def PsDPairStatement : Prop :=
  PsDEraseStatement →
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    (∀ z, (∑ w, torusK d L z w) = 1) →
    ∀ (x s : Torus d L) (σ : Config d L) (a b : ℕ), |pairScore x s σ a b| ≤ 4

def PsDScoreSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L) (n : ℕ),
    (∀ a b, |pairScore x s σ a b| ≤ 4) → |score n x s σ| ≤ 8 * (n:ℝ)^2

def PsDScoreBoundStatement : Prop :=
  TorusProfileStatement →
  ∀ (_p : Parameters) (d : Dim) (L : Side) (x s : Torus d L) (n : ℕ) (σ : Config d L),
    |score n x s σ| ≤ 8 * (n:ℝ)^2

def psDTerm (x s : Torus d L) (n : ℕ) (U : Test d L) : ℕ → Test d L
  | 0 => U
  | j+1 => fun σ => psDTerm x s n U j σ * score (n+2*j) x s σ

def psDGrowth (n j : ℕ) : ℝ := 8^j * ((n:ℝ) + 2*j)^(2*j)

def PsDTermFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (n : ℕ) (U : Test d L),
    First n U → ∀ j, First (n+2*j) (psDTerm x s n U j)

def PsDTermBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L),
    (∀ h (σ : Config d L), |score h x s σ| ≤ 8 * (h:ℝ)^2) →
    ∀ (n : ℕ) (U : Test d L) (j : ℕ) (σ : Config d L),
      |psDTerm x s n U j σ| ≤ psDGrowth n j * |U σ|

def psDRegular (f : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (iteratedDerivWithin j f (Icc 0 1))
      (iteratedDerivWithin (j+1) f (Icc 0 1) θ) (Icc 0 1) θ

def PsDTowerStatement : Prop :=
  ∀ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ), g 0 = f →
    (∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (g j) (g (j+1) θ) (Icc 0 1) θ) →
    psDRegular f ∧ ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1,
      iteratedDerivWithin j f (Icc 0 1) θ = g j θ

def PsDPathStatement : Prop :=
  ExchangeScoreStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L) (n : ℕ) (U : Test d L), s ≠ 0 → 1 ≤ n → First n U →
    psDRegular (along p i B x s U) ∧ ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1,
      iteratedDerivWithin j (along p i B x s U) (Icc 0 1) θ =
        p.t^j * along p i B x s (psDTerm x s n U j) θ

def PsDAlongStatement : Prop :=
  PsTestStatement → PsAmbientStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L) (θ : ℝ) (n m : ℕ) (U V : Test d L) (A R : ℝ),
    First n (fun σ => |U σ|) → First m V → 0 ≤ R →
    (∀ σ, |V σ| ≤ A * |U σ|) →
    |R * along p i B x s V θ| ≤ R * (A * along p i B x s (fun σ => |U σ|) θ)

def PsDSupStatement : Prop :=
  PsTestStatement → PsAmbientStatement →
  ∀ (d : Dim) (L : Side) (n : ℕ) (U : Test d L), First n U →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : Parameters) (i : System) (x s : Torus d L) (θ : ℝ),
      along p i ∅ x s (fun σ => |U σ|) θ ≤ M

def PsDPathBoundStatement : Prop :=
  ExchangeScoreStatement → TorusProfileStatement → PsBasicsStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (x s : Torus d L)
    (n : ℕ) (U : Test d L), s ≠ 0 → 1 ≤ n → First n U →
    ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (along p i ∅ x s U) (Icc 0 1) θ| ≤
        p.t^j * (psDGrowth n j * along p i ∅ x s (fun σ => |U σ|) θ)

def psDOrder (n j : ℕ) : ℝ := ((n + 2*j + 1 : ℕ) : ℝ)

def PsDCancelStatement : Prop :=
  ∀ (C : ℝ) (b n j k : ℕ), 1 ≤ n →
    (1+(k:ℝ))^(n-1) * (1+(k:ℝ))^(2*j) * tailCost C b n k (psDOrder n j) =
      tailCost C b n 0 (psDOrder n j) * (1 / (1+(k:ℝ))^2)

def PsDPolynomialStatement : Prop :=
  PsDCancelStatement → PsBinBoundStatement →
  ∀ (C : ℝ) (b n j k : ℕ), 1 ≤ C → 1 ≤ n →
    bin n k * psDGrowth (n+k) j * tailCost C b n k (psDOrder n j) ≤
      (psDGrowth n j * tailCost C b n 0 (psDOrder n j)) * (1 / (1+(k:ℝ))^2)

def PsDCombineStatement : Prop :=
  ∀ (C t M : ℝ) (b n j k : ℕ), 1 ≤ C → 0 < t → 0 ≤ M →
    bin n k * psDGrowth (n+k) j * tailCost C b n k (psDOrder n j) ≤
      (psDGrowth n j * tailCost C b n 0 (psDOrder n j)) * (1 / (1+(k:ℝ))^2) →
    ∀ y z w : ℝ, |y| ≤ t^j * (psDGrowth (n+k) j * z) →
      z ≤ tailCost C b n k (psDOrder n j) * w → w ≤ M →
      ‖bin n k * y‖ ≤
        (t^j * M * (psDGrowth n j * tailCost C b n 0 (psDOrder n j))) * (1 / (1+(k:ℝ))^2)

def psDUniform (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ θ ∈ Icc (0:ℝ) 1, ‖f k θ‖ ≤ u k

def psDWeighted (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (j : ℕ) (k : ℕ) (θ : ℝ) : ℝ :=
  a k * iteratedDerivWithin j (f k) (Icc 0 1) θ

def PsDUniformStatement : Prop :=
  ExchangeScoreStatement → TorusProfileStatement → PsBasicsStatement → PsBinBoundStatement →
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → psDecay p C →
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U → ∀ x s : Torus d L, s ≠ 0 → ∀ j : ℕ,
      psDUniform (psDWeighted (bin n)
        (fun k => along p i ∅ x s (fun σ => hits n k B σ * U σ)) j)

def PsDInteriorStatement : Prop :=
  ∀ (f f' : ℕ → ℝ → ℝ) (g g' : ℝ → ℝ),
    (∀ k : ℕ, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f k) (f' k θ) (Icc 0 1) θ) →
    (∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' θ) (Icc 0 1) θ) →
    (∀ θ ∈ Icc (0:ℝ) 1, HasSum (fun k => f k θ) (g θ)) → psDUniform f' →
    ∀ θ ∈ Ioo (0:ℝ) 1, HasSum (fun k => f' k θ) (g' θ)

def PsDEndpointStatement : Prop :=
  ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ k : ℕ, ContinuousOn (f k) (Icc 0 1)) → ContinuousOn g (Icc 0 1) →
    psDUniform f → (∀ θ ∈ Ioo (0:ℝ) 1, HasSum (fun k => f k θ) (g θ)) →
    ∀ θ ∈ Icc (0:ℝ) 1, HasSum (fun k => f k θ) (g θ)

def PsDSeriesStatement : Prop :=
  ∀ (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ k, psDRegular (f k)) → psDRegular g →
    (∀ θ ∈ Icc (0:ℝ) 1, HasSum (fun k => a k * f k θ) (g θ)) →
    (∀ j, psDUniform (psDWeighted a f j)) →
    ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1, HasSum (fun k => psDWeighted a f j k θ)
      (iteratedDerivWithin j g (Icc 0 1) θ)

def PsDerivativesStatement : Prop :=
  ExchangeScoreStatement → TorusProfileStatement → PsBasicsStatement → PsBinBoundStatement →
    ∀ (p : Parameters) (C : ℝ), 1 ≤ C → psExpansion p → psDecay p C → psDerivatives p

end Parisi
