module
public import Parisi.Spatial.Model
public import Parisi.Core.Interface
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi
open Spatial Contracts

abbrev XsSpin (d : Dim) (L : Side) := Spin (Torus d L)
abbrev XsH (d : Dim) (L : Side) := XsSpin d L → ℝ
abbrev XsJ (d : Dim) (L : Side) := Features (Torus d L)
abbrev XsY (d : Dim) (L : Side) := Noise (Torus d L)

variable {d : Dim} {L : Side}

def xsNice (U : Test d L) : Prop :=
  Measurable U ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ σ, |U σ| ≤ M) ∧
    ∀ G : Law (XsSpin d L), Integrable U (replicas G).toMeasure

def xsExtend {n : ℕ} (c : Fin n → XsSpin d L) : Config d L :=
  fun a => if h : a < n then c ⟨a,h⟩ else fun _ => true

def xsMean (G : Law (XsSpin d L)) (U : Test d L) : ℝ :=
  ∫ σ, U σ ∂(replicas G).toMeasure

def xsCond (B : Finset (Torus d L)) (H : XsH d L) : Law (XsSpin d L) :=
  pinned (boltzmann H) B

def xsWeight (B : Finset (Torus d L)) (H : XsH d L) (c : XsSpin d L) : ℝ :=
  if c ∈ pinEvent B then Real.exp (H c) else 0

def xsZ (B : Finset (Torus d L)) (H : XsH d L) : ℝ := ∑ c, xsWeight B H c

def xsQ (B : Finset (Torus d L)) (H : XsH d L) (c : XsSpin d L) : ℝ :=
  xsWeight B H c / xsZ B H

def xsMassLaw (B : Finset (Torus d L)) : Prop :=
  ∀ H : XsH d L, 0 < xsZ B H ∧
    ∀ c, (xsCond B H).toMeasure.real {c} = xsQ B H c

def xsFormula (B : Finset (Torus d L)) : Prop :=
  ∀ (H : XsH d L) (n : ℕ) (U : Test d L), First n U →
    xsMean (xsCond B H) U =
      ∑ c : Fin n → XsSpin d L, U (xsExtend c) * ∏ a, xsQ B H (c a)

def XsNiceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (U : Test d L), First n U → xsNice U

def XsWeightsStatement : Prop :=
  SpinKernelStatement → ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), xsMassLaw B

def XsTuplesStatement : Prop :=
  ReplicasStatement → ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)),
    xsMassLaw B → xsFormula B

def xsEnergy (h : XsH d L) (y : XsY d L) : XsH d L :=
  fun c => (∑ j, y j * feature c j) + h c

def xsEval (B : Finset (Torus d L)) (h : XsH d L) (U : Test d L) (y : XsY d L) : ℝ :=
  xsMean (xsCond B (xsEnergy h y)) U

def xsLine (y : XsY d L) (j : XsJ d L) (r : ℝ) : XsY d L :=
  y + r • Pi.single j (1 : ℝ)

def xsMag (G : Law (XsSpin d L)) (j : XsJ d L) : ℝ :=
  ∫ c, feature c j ∂G.toMeasure

def xsSum (n : ℕ) (j : XsJ d L) (σ : Config d L) : ℝ :=
  ∑ a ∈ Finset.range n, feature (σ a) j

def xsInsert (n : ℕ) (j : XsJ d L) (U : Test d L) : Test d L :=
  fun σ => U σ * (xsSum n j σ - n * feature (σ n) j)

def xsCentered (n : ℕ) (j : XsJ d L) (G : Law (XsSpin d L)) (U : Test d L) :
    Test d L := fun σ => U σ * (xsSum n j σ - n * xsMag G j)

def xsDQ (B : Finset (Torus d L)) (h : XsH d L) (y : XsY d L) (j : XsJ d L) : Prop :=
  ∀ c, HasDerivAt (fun r => xsQ B (xsEnergy h (xsLine y j r)) c)
    (xsQ B (xsEnergy h y) c * (feature c j - xsMag (xsCond B (xsEnergy h y)) j)) 0

def XsSmoothStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), xsMassLaw B → xsFormula B →
    ∀ (h : XsH d L) (n : ℕ) (U : Test d L), First n U →
      ContDiff ℝ 2 (xsEval B h U)

def XsWeightLineStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (h : XsH d L) (y : XsY d L)
      (j : XsJ d L) (c : XsSpin d L),
    HasDerivAt (fun r => xsWeight B (xsEnergy h (xsLine y j r)) c)
      (xsWeight B (xsEnergy h y) c * feature c j) 0

def XsQuotientStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), xsMassLaw B →
    ∀ (h : XsH d L) (y : XsY d L) (j : XsJ d L),
    (∀ c, HasDerivAt (fun r => xsWeight B (xsEnergy h (xsLine y j r)) c)
      (xsWeight B (xsEnergy h y) c * feature c j) 0) → xsDQ B h y j

def xsProdRule : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ → ℝ) (a : Fin n → ℝ),
    (∀ i, HasDerivAt (q i) (q i 0 * a i) 0) →
    HasDerivAt (fun r => ∏ i, q i r) ((∏ i, q i 0) * ∑ i, a i) 0

def XsProductStatement : Prop := xsProdRule

def XsCenteredStatement : Prop :=
  xsProdRule → ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), xsFormula B →
    ∀ (h : XsH d L) (y : XsY d L) (j : XsJ d L), xsDQ B h y j →
    ∀ (n : ℕ) (U : Test d L), First n U →
    let G := xsCond B (xsEnergy h y)
    HasDerivAt (fun r => xsEval B h U (xsLine y j r)) (xsMean G (xsCentered n j G U)) 0

def XsFreshStatement : Prop :=
  ReplicasStatement → ∀ (d : Dim) (L : Side) (G : Law (XsSpin d L))
    (j : XsJ d L) (n : ℕ) (U : Test d L), First n U → xsNice U →
    xsMean G (fun σ => U σ * feature (σ n) j) = xsMean G U * xsMag G j

def XsRecenterStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (XsSpin d L)) (j : XsJ d L) (n : ℕ) (U : Test d L),
    xsNice U → xsNice (xsInsert n j U) →
    xsMean G (fun σ => U σ * feature (σ n) j) = xsMean G U * xsMag G j →
    xsMean G (xsCentered n j G U) = xsMean G (xsInsert n j U)

def XsInsertSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (j : XsJ d L) (U : Test d L), First n U →
    First (n+1) (xsInsert n j U)

def xsLineRule (B : Finset (Torus d L)) : Prop :=
  ∀ (h : XsH d L) (y : XsY d L) (j : XsJ d L) (n : ℕ) (U : Test d L), First n U →
    HasDerivAt (fun r => xsEval B h U (xsLine y j r)) (xsEval B h (xsInsert n j U) y) 0

def XsFirstStatement : Prop :=
  SpinKernelStatement → ReplicasStatement →
    ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), xsLineRule B

def xsJets (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L) : Prop :=
  ∀ (y : XsY d L) (j : XsJ d L),
    fderiv ℝ (xsEval B h U) y (Pi.single j 1) = xsEval B h (xsInsert n j U) y ∧
    Local.secondDir (xsEval B h U) y (Pi.single j 1) =
      xsEval B h (xsInsert (n+1) j (xsInsert n j U)) y

def XsDirectionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (f g : XsY d L → ℝ) (j : XsJ d L),
    ContDiff ℝ 2 f →
    (∀ y, HasDerivAt (fun r => f (xsLine y j r)) (g y) 0) →
    ∀ (y : XsY d L) (c : ℝ), HasDerivAt (fun r => g (xsLine y j r)) c 0 →
    fderiv ℝ f y (Pi.single j 1) = g y ∧ Local.secondDir f y (Pi.single j 1) = c

def XsFeatureStatement : Prop :=
  ∀ (d : Dim) (L : Side) (c : XsSpin d L) (j : XsJ d L), |feature c j| = 1

def XsInsertSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side), (∀ (c : XsSpin d L) (j : XsJ d L), |feature c j| = 1) →
    ∀ (n : ℕ) (j : XsJ d L) (U : Test d L) (M : ℝ), (∀ σ, |U σ| ≤ M) →
      ∀ σ, |xsInsert n j U σ| ≤ M * (2 * n)

def XsEnvelopeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L),
    xsNice U → xsJets B h n U →
    (∀ (k : ℕ) (j : XsJ d L) (F : Test d L) (M : ℝ), (∀ σ, |F σ| ≤ M) →
      ∀ σ, |xsInsert k j F σ| ≤ M * (2 * k)) → Local.heatDomination (xsEval B h U)

def xsRegular (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L) : Prop :=
  ContDiff ℝ 2 (xsEval B h U) ∧ xsJets B h n U ∧ Local.heatDomination (xsEval B h U)

def XsHeatRegularStatement : Prop :=
  SpinKernelStatement → ReplicasStatement →
    ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (h : XsH d L) (n : ℕ) (U : Test d L),
      First n U → xsRegular B h n U

end Parisi
