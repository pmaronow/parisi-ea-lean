module
public import Parisi.ExchangeScore.Statements.Endpoint

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def xsCompare (p : Parameters) (i : System) (B : Finset (Torus d L)) (x s : Torus d L) : Prop :=
  ∀ (n m : ℕ) (F G : Test d L), First n F → First m G → ∀ C : ℝ, 0 ≤ C →
    (∀ σ, |F σ| ≤ C * G σ) → ∀ θ : ℝ,
    |along p i B x s F θ| ≤ C * along p i B x s G θ

def XsCompareSampleStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (K : Mat d L) (i : System)
    (B : Finset (Torus d L)) (F G : Test d L), xsNice F → xsNice G →
    xsSampleOK p K i B F → xsSampleOK p K i B G →
    ∀ C : ℝ, 0 ≤ C → (∀ σ, |F σ| ≤ C * G σ) →
    |markedAverage p K (amp d L i ∅) B (fun _ => F)| ≤
      C * markedAverage p K (amp d L i ∅) B (fun _ => G)

def XsCompareStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L), xsCompare p i B x s

def XsSpeedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L), xsSmall x s → xsCompare p i B x s →
    ∀ U : Test d L, First 2 U → (∀ σ, 0 ≤ U σ) →
    First (2+2) (fun σ => U σ * score 2 x s σ) →
    ∀ θ : ℝ, 0 ≤ along p i B x s U θ ∧
      |p.t * along p i B x s (fun σ => U σ * score 2 x s σ) θ| ≤
        32 * p.t * along p i B x s U θ

def XsGronwallStatement : Prop :=
  ∀ (f g : ℝ → ℝ) (a : ℝ), 0 ≤ a → xsClosed f g →
    (∀ θ ∈ Icc (0:ℝ) 1, 0 ≤ f θ ∧ |g θ| ≤ a * f θ) →
    ∀ θ ∈ Icc (0:ℝ) 1, f θ ≤ Real.exp a * f 0

def xsDom (p : Parameters) (i : System) (B : Finset (Torus d L)) (x s : Torus d L) : Prop :=
  ∀ (U : Test d L), First 2 U → (∀ σ, 0 ≤ U σ) → ∀ θ ∈ Icc (0:ℝ) 1,
    along p i B x s U θ ≤ Real.exp (32 * p.t) * expect p i B U

def XsDominationStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L), xsSmall x s → xsCompare p i B x s →
    xsDerivatives p i B x s → xsDom p i B x s

def xsIter (n j : ℕ) (x s : Torus d L) (U : Test d L) : Test d L :=
  fun σ => U σ * ∏ k ∈ Finset.range j, score (n+2*k) x s σ

def xsIterSlots (n : ℕ) (x s : Torus d L) (U : Test d L) : Prop :=
  ∀ j, First (n+2*j) (xsIter n j x s U)

def XsIterSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L),
    (∀ (k : ℕ) (F : Test d L), First k F → First (k+2) (fun σ => F σ * score k x s σ)) →
    ∀ (n : ℕ) (U : Test d L), First n U → xsIterSlots n x s U

def xsTerm (p : Parameters) (i : System) (B : Finset (Torus d L)) (x s : Torus d L)
    (n : ℕ) (U : Test d L) (j : ℕ) (θ : ℝ) : ℝ :=
  p.t ^ j * along p i B x s (xsIter n j x s U) θ

def XsIterStepStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L), xsDerivatives p i B x s →
    ∀ (n : ℕ) (U : Test d L), 1 ≤ n → xsIterSlots n x s U →
      ∀ j, xsClosed (xsTerm p i B x s n U j) (xsTerm p i B x s n U (j+1))

def XsIterChainStatement : Prop :=
  ∀ (f : ℝ → ℝ) (T : ℕ → ℝ → ℝ), T 0 = f → (∀ j, xsClosed (T j) (T (j+1))) →
    ∀ j, ContinuousOn (T j) (Icc 0 1) ∧
    ∀ θ ∈ Icc (0:ℝ) 1, iteratedDerivWithin j f (Icc 0 1) θ = T j θ

def XsIterSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L), xsSmall x s →
    ∀ (n j : ℕ) (U : Test d L) (σ : Config d L),
      |xsIter n j x s U σ| ≤ (8:ℝ)^j * ((n+2*j : ℕ) : ℝ)^(2*j) * |U σ|

def XsTermBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L), xsCompare p i B x s →
    ∀ (n j : ℕ) (U : Test d L), First n U → xsIterSlots n x s U →
    (∀ σ, |xsIter n j x s U σ| ≤ (8:ℝ)^j * ((n+2*j : ℕ) : ℝ)^(2*j) * |U σ|) →
    ∀ θ, |xsTerm p i B x s n U j θ| ≤
      (8*p.t)^j * ((n+2*j : ℕ) : ℝ)^(2*j) * along p i B x s (fun σ => |U σ|) θ

def xsCoeff (t : ℝ) (n j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, t * (2 * (((n+2*k : ℕ) : ℝ)^2))

def XsCoeffStatement : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ n m : ℕ, 1 ≤ m →
    (∑ j ∈ Finset.range (2*m), xsCoeff t n j / (Nat.factorial j : ℝ)) ≤
      (32 * (1+t) * ((n : ℝ) + m)^2)^(2*m)

def xsOrders (p : Parameters) (i : System) (B : Finset (Torus d L)) (x s : Torus d L) : Prop :=
  ∀ (n : ℕ) (U : Test d L), 1 ≤ n → First n U → xsIterSlots n x s U ∧
    ∀ j, ContinuousOn (xsTerm p i B x s n U j) (Icc 0 1) ∧
    ∀ θ ∈ Icc (0:ℝ) 1, iteratedDerivWithin j (along p i B x s U) (Icc 0 1) θ =
      xsTerm p i B x s n U j θ ∧
      |iteratedDerivWithin j (along p i B x s U) (Icc 0 1) θ| ≤
        (8*p.t)^j * ((n+2*j : ℕ) : ℝ)^(2*j) * along p i B x s (fun σ => |U σ|) θ

def XsOrdersStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L), xsSmall x s → xsCompare p i B x s →
    xsDerivatives p i B x s → xsOrders p i B x s

end Parisi
