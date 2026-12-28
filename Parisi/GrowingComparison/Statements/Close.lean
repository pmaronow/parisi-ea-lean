module
public import Parisi.GrowingComparison.Statements.Iteration

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def gcP (p : Parameters) (i : System) (B : Finset (Torus d L)) : ℝ :=
  expect p i B (fun σ => grad d L σ 0 ^ 2)

def gcZ (p : Parameters) (i : System) (B : Finset (Torus d L)) : ℝ :=
  expect p i B (fun σ => gradLo d L σ 0 * gradHi d L σ 0)

def gcExpandStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)),
    GcExpectation p d L → gcFieldsAtZero d L →
    (∀ σ, grad d L σ 0 = gradLo d L σ 0 + gradHi d L σ 0) →
    gcP p i B = gcJ p i B + gcZ p i B + gcQ p i B

def gcCrossStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (A m : ℕ)
    (T K E : ℝ), nearPins B → symmetricPins B → extended d A m B.card 2 2 2 →
    pairingBound p T A d L → budget d T m ≤ K → 0 ≤ eta d →
    Real.rpow d.val (T - (m : ℝ)) ≤ E →
    ∀ i, 0 ≤ g p d L i → |gcZ p i B| ≤ K * eta d * g p d L i + E

def gcSubtractStatement : Prop :=
  ∀ P P' J J' Z Z' Q Q' e u v w : ℝ,
    P = J+Z+Q → P' = J'+Z'+Q' → |P-P'| ≤ e → |J-J'| ≤ u →
    |Z| ≤ v → |Z'| ≤ w → Q ≤ Q'+e+u+v+w

def gcPinArithmeticStatement : Prop :=
  ∀ Q e K R t x y E : ℝ, e ≤ E → 128 ≤ K → 0 ≤ t → t ≤ R → 0 ≤ x → 0 ≤ y →
    Q+e+(8*K^2*R*(x+y)+8*E)+(K*t*x+E)+(K*t*y+E) ≤
      Q+9*K^2*R*(x+y)+11*E

def gcPinnedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (A m q : ℕ)
    (D T K E : ℝ), GcExpectation p d L → nearPins B → symmetricPins B →
    extended d A m B.card 2 2 2 → pairingBound p T A d L → GcControl d m q D T K E →
    (∀ i, 0 ≤ g p d L i) → evenDiff p B 1 ≤ gcFloor d m →
    |gcJ p .original B - gcJ p .auxiliary B| ≤ 8*K^2*gcLoss d*gSum p d L+8*E →
    gcQ p .original B ≤ gcQ p .auxiliary B + 9*K^2*gcLoss d*gSum p d L+11*E

def gcUnpinStatement : Prop :=
  ∀ x y Q Q' K R E e : ℝ, 0 ≤ K → x ≤ 4*K*Q+e → Q' ≤ 4*K*y+e →
    Q ≤ Q'+9*K^2*R*(x+y)+11*E →
    x ≤ 36*K^3*R*x + ((16*K^2+36*K^3*R)*y+4*K*e+44*K*E+e)

def gcAuxErrorStatement : Prop :=
  ∀ K R y E e : ℝ, 128 ≤ K → R ≤ 1 → 0 ≤ y → y ≤ e → e ≤ E →
    (16*K^2+36*K^3*R)*y+4*K*e+44*K*E+e ≤ 101*K^3*E

def gcCloseStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (C D T : ℝ), 0 < C → 4 ≤ order a d →
    let m := order a d
    let K := budget d C m
    let E := gcError d C (rounds a d)
    GcControl d m (rounds a d) D T K E → (∀ i, 0 ≤ g p d L i) →
    gcHighBounds p B K (gcFloor d m) → g p d L .auxiliary ≤ gcFloor d m →
    gcQ p .original B ≤ gcQ p .auxiliary B + 9*K^2*gcLoss d*gSum p d L+11*E →
    g p d L .original ≤ budget d (4*C) m * gcLoss d * g p d L .original +
      gcError d (4*C) (rounds a d)

def gcPointStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (a : ℝ) (c A : ℕ) (d : Dim) (L : Side)
    (B W : Finset (Torus d L)) (U C D T : ℝ),
    0 < C → 0 < T → D+2 ≤ C → T ≤ C →
    scheduleOK a c A d → GcStar p (gcCap a A d) B W →
    GcScales d (order a d) U (budget d C (order a d)) →
    scalarBounds a D d → scalarBounds a (4*C) d →
    recursionFacts p c D (8*A^2) d L → discrepancyFacts p B →
    (∀ i, pinLaw p U i B) → pairingBound p T (8*A^2) d L →
    spectralFacts p d L .original → SpectrumFacts d L → chainFacts d L → auxFacts p d L →
    g p d L .auxiliary ≤ 4 * Real.exp (-(Real.log d.val)^5 / 2) →
    g p d L .original ≤ (scale d a)⁻¹

end Parisi
