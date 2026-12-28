module
public import Parisi.GrowingComparison.Statements.Root
public import Parisi.GrowingComparison.Statements.Scales

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def gcCap (a : ℝ) (A : ℕ) (d : Dim) : ℕ := A * order a d ^ 4

structure GcStar (p : Parameters) (M : ℕ) (B W : Finset (Torus d L)) : Prop where
  footprint : starFootprint M M B W
  ref : referenceBound p M B W (smallError d)
  few : gcSmallPins d B.card
  even : evenDiff p B 1 ≤ smallError d

def gcCapacityStatement : Prop :=
  ∀ (a : ℝ) (c A : ℕ) (d : Dim), 1 ≤ A → scheduleOK a c A d →
    1 ≤ gcCap a A d ∧ gcCap a A d + gcCap a A d < d.val

def gcStarStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ (L : Side) (M : ℕ), 1 ≤ M →
    M+M < d.val → gcSmallPins d (starBudget M M) →
    1 ≤ Real.sqrt (Real.log d.val) →
    (∀ b, gcSmallPins d b → (b : ℝ) ≤ Real.sqrt (Real.log d.val)) →
    ∃ B W : Finset (Torus d L), GcStar p M B W

def gcRegimeStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (c A : ℕ) (d : Dim) (L : Side) (B W : Finset (Torus d L)),
    scheduleOK a c A d → GcStar p (gcCap a A d) B W → ∀ j ≤ rounds a d + 1,
    let m := order a d
    extended d (8*A^2) m B.card (countAt c m j) (countAt c m j) (radiusAt c m j)

def gcInitialStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (c A : ℕ) (d : Dim) (L : Side) (B W : Finset (Torus d L)),
    scheduleOK a c A d → GcStar p (gcCap a A d) B W →
    extended d (8*A^2) (order a d) B.card 2 2 2

def gcPath (p : Parameters) (B : Finset (Torus d L)) (c m j : ℕ) : ℝ :=
  discrepancy p B (countAt c m j) (countAt c m j) (radiusAt c m j)

def gcAdvanceStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c m j : ℕ) (D w' : ℝ),
    comparisonRHS p c D w' m (countAt c m j) (countAt c m j) (radiusAt c m j) B =
      budget d D m * w' * gSum p d L + Real.rpow d.val (D - (m : ℝ)/2) +
      Real.rpow d.val (-1+D/m) * gcPath p B c m (j+1)

def gcIterationStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (c A : ℕ) (d : Dim) (L : Side) (B W : Finset (Torus d L))
    (D : ℝ), scheduleOK a c A d → GcStar p (gcCap a A d) B W →
    recursionFacts p c D (8*A^2) d L → discrepancyFacts p B → scalarBounds a D d →
    0 ≤ gSum p d L →
    gcPath p B c (order a d) 1 ≤ 2 * budget d D (order a d) * gSum p d L +
      Real.rpow d.val (D + 2 - rounds a d)

def gcPositiveStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A m : ℕ) (D : ℝ), GcExpectation p d L → chainFacts d L → nearPins B →
    extended d A m B.card 2 2 2 → recursionFacts p c D A d L →
    |gcJ p .original B - gcJ p .auxiliary B| ≤
      4 * (budget d D m * eta d * gSum p d L + Real.rpow d.val (D - (m : ℝ)/2) +
        Real.rpow d.val (-1+D/m) * gcPath p B c m 1)

structure GcControl (d : Dim) (m q : ℕ) (D T K E : ℝ) : Prop where
  large : 128 ≤ K
  etaNonneg : 0 ≤ eta d
  lossNonneg : 0 ≤ gcLoss d
  lossSmall : gcLoss d ≤ 1
  mult : budget d D m ≤ K
  pair : budget d T m ≤ K
  initial : Real.rpow d.val (D - (m : ℝ)/2) ≤ E
  terminal : Real.rpow d.val (D + 2 - (q : ℝ)) ≤ E
  cross : Real.rpow d.val (T - (m : ℝ)) ≤ E
  floor : gcFloor d m ≤ E
  ratio : 0 ≤ Real.rpow d.val (-1+D/m)
  ratioOne : Real.rpow d.val (-1+D/m) ≤ 1
  ratioK : Real.rpow d.val (-1+D/m) ≤ K * (d.val : ℝ)⁻¹

def gcControlStatement : Prop :=
  ∀ (a U C D T : ℝ) (d : Dim) (L : Side), 0 < T → D+2 ≤ C → T ≤ C →
    momentRange d (order a d) → SpectrumFacts d L →
    GcScales d (order a d) U (budget d C (order a d)) →
    GcControl d (order a d) (rounds a d) D T (budget d C (order a d)) (gcError d C (rounds a d))

def gcSubstituteStatement : Prop :=
  ∀ b K t g' u v E r z : ℝ, 0 ≤ t → 0 ≤ g' → 0 ≤ E → b ≤ K → u ≤ E → v ≤ E →
    0 ≤ r → r ≤ 1 → z ≤ 2*b*g'+v →
    4 * (b*t*g'+u+r*z) ≤ (4*K*t+8*K*r)*g'+8*E

def gcCollectStatement : Prop :=
  ∀ K t s r g' : ℝ, 128 ≤ K → 0 ≤ t → 0 ≤ g' → r ≤ K*s →
    (4*K*t+8*K*r)*g' ≤ 8*K^2*(t+s)*g'

def gcLowStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (a : ℝ) (c A : ℕ) (d : Dim) (L : Side)
    (B W : Finset (Torus d L)) (D T K E : ℝ),
    GcExpectation p d L → chainFacts d L → scheduleOK a c A d →
    GcStar p (gcCap a A d) B W → recursionFacts p c D (8*A^2) d L →
    discrepancyFacts p B → scalarBounds a D d → 0 ≤ gSum p d L →
    GcControl d (order a d) (rounds a d) D T K E →
    |gcJ p .original B - gcJ p .auxiliary B| ≤ 8*K^2*gcLoss d*gSum p d L+8*E

end Parisi
