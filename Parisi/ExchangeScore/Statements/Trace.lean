module
public import Parisi.ExchangeScore.Statements.Rows
public import Parisi.ExchangeScore.Statements.Finite
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts Local

variable {d : Dim} {L : Side}

def xsLast (n : ℕ) (σ : Config d L) : Config d L := σ ∘ Equiv.swap n (n+1)

def xsDouble (n : ℕ) (j : XsJ d L) (U : Test d L) : Test d L :=
  xsInsert (n+1) j (xsInsert n j U)

def xsBlock (n : ℕ) (j : XsJ d L) (U : Test d L) : Test d L :=
  fun σ => U σ * xsPairs n (fun a b => feature (σ a) j * feature (σ b) j)

def xsSquare (n : ℕ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ a, |f a| = 1) →
    (∑ a ∈ Finset.range n, f a)^2 =
      n + 2 * (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, f a * f b)

def XsSquareStatement : Prop := ∀ n, xsSquare n

def xsHalf (n : ℕ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ a, |f a| = 1) →
    let S := ∑ a ∈ Finset.range n, f a
    (S - n * f n) * (S + f n - (n+1 : ℝ) * f (n+1)) =
      2 * xsPairs n (fun a b => f a * f b) + (n+1 : ℝ) * S * (f n - f (n+1))

def XsHalfStatement : Prop :=
  ∀ n : ℕ, xsSquare n → 2 * ((n+1).choose 2 : ℝ) = (n : ℝ) * (n+1) → xsHalf n

def xsSymm (n : ℕ) (F H : Test d L) : Prop :=
  ∀ σ, F σ + F (xsLast n σ) = 2 * (H σ + H (xsLast n σ))

def XsAntisymmetricStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ), xsHalf n →
    (∀ (c : XsSpin d L) (j : XsJ d L), |feature c j| = 1) →
    ∀ (j : XsJ d L) (U : Test d L), First n U →
      xsSymm n (xsDouble n j U) (xsBlock n j U)

def XsRelabelStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (XsSpin d L)) (n : ℕ) (F H : Test d L),
    xsNice F → xsNice H → xsSymm n F H → xsMean G F = 2 * xsMean G H

def XsBlockSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (j : XsJ d L) (U : Test d L), First n U →
    First (n+2) (xsBlock n j U)

def XsTwiceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (XsSpin d L)) (n : ℕ) (j : XsJ d L) (U : Test d L),
    First n U → xsMean G (xsDouble n j U) = 2 * xsMean G (xsBlock n j U)

def XsBlockSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (x s : Torus d L), xsContract p x s →
    ∀ (n : ℕ) (U : Test d L) (σ : Config d L),
      (∑ j, xsSlope p x s j * xsBlock n j U σ) = p.t * (U σ * score n x s σ)

def XsAverageBlocksStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (XsSpin d L)) (p : Parameters) (x s : Torus d L)
    (n : ℕ) (U : Test d L),
    (∀ j, xsNice (xsBlock n j U)) →
    (∀ j, xsMean G (xsDouble n j U) = 2 * xsMean G (xsBlock n j U)) →
    (∀ σ, (∑ j, xsSlope p x s j * xsBlock n j U σ) = p.t * (U σ * score n x s σ)) →
    (∑ j, xsSlope p x s j / 2 * xsMean G (xsDouble n j U)) =
      p.t * xsMean G (fun σ => U σ * score n x s σ)

def xsTrace (p : Parameters) (x s : Torus d L) (B : Finset (Torus d L))
    (h : XsH d L) (n : ℕ) (U : Test d L) : Prop :=
  ∀ y : XsY d L,
    (∑ j, xsSlope p x s j / 2 * secondDir (xsEval B h U) y (Pi.single j 1)) =
      p.t * xsEval B h (fun σ => U σ * score n x s σ) y

def XsTraceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (x s : Torus d L), xsContract p x s →
    ∀ (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L),
      First n U → xsJets B h n U → xsTrace p x s B h n U

def xsHeatOK (v w : XsY d L) (f : XsY d L → ℝ) : Prop :=
  ContinuousOn (heatRate v w f) (Icc 0 1) ∧
  ∀ θ ∈ Icc (0 : ℝ) 1,
    Integrable (fun z => f (heatPoint v w θ z)) (iid (XsJ d L)).toMeasure ∧
    (∀ j, Integrable (fun z => secondDir f (heatPoint v w θ z) (Pi.single j 1))
      (iid (XsJ d L)).toMeasure) ∧
    HasDerivWithinAt (heatMean v w f) (heatRate v w f θ) (Icc 0 1) θ

def XsHeatPathStatement : Prop :=
  HeatStatement → SpinKernelStatement → ReplicasStatement →
    ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L),
      First n U → ∀ v w : XsY d L, (∀ j, 0 ≤ v j) → (∀ j, 0 ≤ w j) →
        xsHeatOK v w (xsEval B h U)

def xsV (p : Parameters) (d : Dim) (L : Side) := xsVar p (torusK d L)
def xsW (p : Parameters) (x s : Torus d L) := xsVar p (swappedProfile x s 1)

def XsVarianceStatement : Prop :=
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    ∀ (p : Parameters) (x s : Torus d L),
      (∀ j, 0 ≤ xsV p d L j) ∧ (∀ j, 0 ≤ xsW p x s j)

def XsProfileLineStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (x s : Torus d L) (θ : ℝ)
    (z : XsY d L) (h : XsH d L),
    xsEnergy h (heatPoint (xsV p d L) (xsW p x s) θ z) =
      fun c => profileEnergy p (swappedProfile x s θ) z c + h c

def xsClosed (f g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 1) ∧
    ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g θ) (Icc 0 1) θ

def xsFixed (p : Parameters) (B : Finset (Torus d L)) (x s : Torus d L)
    (h : XsH d L) (U : Test d L) : ℝ → ℝ :=
  heatMean (xsV p d L) (xsW p x s) (xsEval B h U)

def XsRateStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (x s : Torus d L)
    (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L),
    xsHeatOK (xsV p d L) (xsW p x s) (xsEval B h U) → xsTrace p x s B h n U →
    xsClosed (xsFixed p B x s h U)
      (fun θ => p.t * xsFixed p B x s h (fun σ => U σ * score n x s σ) θ)

def XsConditionalStatement : Prop :=
  HeatStatement → SpinKernelStatement → ReplicasStatement →
    ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    ∀ (p : Parameters) (x s : Torus d L), s ≠ 0 →
    ∀ (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L), First n U →
      xsClosed (xsFixed p B x s h U)
        (fun θ => p.t * xsFixed p B x s h (fun σ => U σ * score n x s σ) θ)

end Parisi
