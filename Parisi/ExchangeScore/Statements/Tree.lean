module
public import Parisi.ExchangeScore.Statements.Trace

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def xsOffset (i : System) (τ : Tree d L) : XsH d L :=
  fun c => Real.log (extra (amp d L i ∅) τ c)

def xsSample (p : Parameters) (K : Mat d L) (i : System) (B : Finset (Torus d L))
    (U : Test d L) (ω : Env d L) : ℝ :=
  xsMean ((auxSpin p K (amp d L i ∅)).conditionPlus B ω) U

def xsSampleOK (p : Parameters) (K : Mat d L) (i : System) (B : Finset (Torus d L))
    (U : Test d L) : Prop :=
  Measurable (xsSample p K i B U) ∧ Integrable (xsSample p K i B U) (ambient d L) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |xsSample p K i B U ω| ≤ M

def XsMeasureStatement : Prop :=
  ∀ (d : Dim) (L : Side), IsProbabilityMeasure (treeLaw d L) ∧
    IsProbabilityMeasure (ambient d L)

def XsSampleStatement : Prop :=
  ReplicasStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    IsProbabilityMeasure (ambient d L) →
    ∀ (K : Mat d L) (i : System) (B : Finset (Torus d L)) (U : Test d L),
      xsNice U → xsSampleOK p K i B U

def xsPathF (p : Parameters) (i : System) (B : Finset (Torus d L)) (x s : Torus d L)
    (U : Test d L) (τ : Tree d L) : ℝ → ℝ := xsFixed p B x s (xsOffset i τ) U

def xsMixOK (p : Parameters) (i : System) (B : Finset (Torus d L)) (x s : Torus d L)
    (U : Test d L) : Prop :=
  (∀ θ, Integrable (fun τ => xsPathF p i B x s U τ θ) (treeLaw d L)) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ τ θ, |xsPathF p i B x s U τ θ| ≤ M) ∧
  along p i B x s U = fun θ => ∫ τ, xsPathF p i B x s U τ θ ∂treeLaw d L

def XsFubiniStatement : Prop :=
  ∀ (d : Dim) (L : Side), IsProbabilityMeasure (treeLaw d L) →
    ∀ (p : Parameters) (i : System) (B : Finset (Torus d L)) (x s : Torus d L)
      (U : Test d L), xsNice U →
    (∀ θ, xsSampleOK p (swappedProfile x s θ) i B U) →
    (∀ (θ : ℝ) (z : XsY d L) (h : XsH d L),
      xsEnergy h (Local.heatPoint (xsV p d L) (xsW p x s) θ z) =
        fun c => profileEnergy p (swappedProfile x s θ) z c + h c) →
    xsMixOK p i B x s U

def XsMixStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L)
      (n : ℕ) (U : Test d L), First n U → xsMixOK p i B x s U

def xsTreeInt (d : Dim) (L : Side) (F : Tree d L → ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, Integrable (fun τ => F τ θ) (treeLaw d L)

def xsTreeMean (F : Tree d L → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ τ, F τ θ ∂treeLaw d L

def XsRateContinuityStatement : Prop :=
  ∀ (d : Dim) (L : Side), IsProbabilityMeasure (treeLaw d L) →
    ∀ (G : Tree d L → ℝ → ℝ) (M : ℝ), xsTreeInt d L G →
    (∀ τ θ, |G τ θ| ≤ M) → (∀ τ, ContinuousOn (G τ) (Icc 0 1)) →
    ContinuousOn (xsTreeMean G) (Icc 0 1)

def xsLipschitz (F : Tree d L → ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ (τ : Tree d L) (x : ℝ), x ∈ Icc (0:ℝ) 1 → ∀ y ∈ Icc (0:ℝ) 1,
    |F τ y - F τ x| ≤ M * |y-x|

def XsSlopeBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F G : Tree d L → ℝ → ℝ) (M : ℝ),
    (∀ τ, xsClosed (F τ) (G τ)) → (∀ τ θ, |G τ θ| ≤ M) → xsLipschitz F M

def XsSlopeIntegralStatement : Prop :=
  ∀ (d : Dim) (L : Side), IsProbabilityMeasure (treeLaw d L) →
    ∀ (F G : Tree d L → ℝ → ℝ) (M : ℝ), xsTreeInt d L F → xsTreeInt d L G →
    xsLipschitz F M → (∀ τ, xsClosed (F τ) (G τ)) →
    ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (xsTreeMean F) (xsTreeMean G θ) (Icc 0 1) θ

def XsTreeCalculusStatement : Prop :=
  ∀ (d : Dim) (L : Side), IsProbabilityMeasure (treeLaw d L) →
    ∀ (F G : Tree d L → ℝ → ℝ) (M : ℝ), xsTreeInt d L F → xsTreeInt d L G →
    (∀ τ θ, |G τ θ| ≤ M) → (∀ τ, xsClosed (F τ) (G τ)) →
    xsClosed (xsTreeMean F) (xsTreeMean G)

def xsDerivatives (p : Parameters) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L) : Prop :=
  ∀ (n : ℕ) (U : Test d L), 1 ≤ n → First n U →
    xsClosed (along p i B x s U)
      (fun θ => p.t * along p i B x s (fun σ => U σ * score n x s σ) θ)

def XsDerivativeStatement : Prop :=
  HeatStatement → SpinKernelStatement → ReplicasStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side), ValidProfile (torusK d L) → auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L), s ≠ 0 →
      xsDerivatives p i B x s

end Parisi
