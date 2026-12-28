module
public import Parisi.ComparisonRecursion.Statements.Expect
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

def crM (p : Parameters) (n m : ℕ) : ℝ :=
  32 * (1+p.t) * ((n:ℝ)+4*m+1)^2

def crH (d : Dim) (K : ℝ) (m : ℕ) : ℝ := Real.rpow d.val (K-(m:ℝ)/2)

def crWide (A c : ℕ) : ℕ := A+1+2*(c+1)

def crFloor (p : Parameters) (A : ℕ) : ℝ := 64*(1+p.t)+4*((A:ℝ)+6)

structure CRNumbers (p : Parameters) (d : Dim) (K : ℝ) (m n v R : ℕ) : Prop where
  range : momentRange d m
  etaB : 0 ≤ eta d ∧ eta d ≤ 1
  small : smallError d ≤ Real.rpow d.val (-(m:ℝ))
  base : 16 ≤ budget d K m
  constant : K ≤ budget d K m
  moment : Real.exp (K * (m:ℝ)^5) ≤ budget d K m
  count : (v:ℝ) ≤ budget d K m
  steps : 2*(m:ℝ) ≤ budget d K m
  radiusCost : (2+(R:ℝ))^(2*m) ≤ budget d K m
  word : crM p n m ^ (2*m) ≤ budget d K m
  pairs : ((n:ℝ)+4*m+1)^2 ≤ budget d K m

def CRThresholdStatement : Prop :=
  ∀ A : ℕ, ∀ᶠ d : Dim in atTop,
    (0 ≤ eta d ∧ eta d ≤ 1) ∧
    ∀ m : ℕ, 4 ≤ m → (m:ℝ)^20 ≤ ((A:ℝ)+1)*Real.log d.val →
      (m:ℝ)^6 ≤ Real.log d.val

def CRRangeStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (K : ℝ), 4 ≤ m → (m:ℝ)^6 ≤ Real.log d.val → 1 ≤ K →
    momentRange d m ∧ smallError d ≤ Real.rpow d.val (-(m:ℝ)) ∧
    16 ≤ budget d K m ∧ K ≤ budget d K m ∧
    Real.exp (K * (m:ℝ)^5) ≤ budget d K m

def CRSizeStatement : Prop :=
  ∀ (p : Parameters) (A : ℕ) (K : ℝ) (m v R : ℕ),
    crFloor p A ≤ K → 4 ≤ m → v ≤ (A+1)*m^4 →
    Real.log (2+(R:ℝ)) ≤ ((A:ℝ)+1)*m^3 →
    let X := Real.exp (K*(m:ℝ)^5)
    (v:ℝ) ≤ X ∧ 2*(m:ℝ) ≤ X ∧ (2+(R:ℝ))^(2*m) ≤ X

def CRWordCostStatement : Prop :=
  ∀ (p : Parameters) (A : ℕ) (K : ℝ) (m n : ℕ),
    crFloor p A ≤ K → 4 ≤ m → n ≤ (A+1)*m^4 →
    crM p n m ^ (2*m) ≤ Real.exp (K*(m:ℝ)^5) ∧
    ((n:ℝ)+4*m+1)^2 ≤ crM p n m ^ (2*m)

def CRArithmeticStatement : Prop :=
  ∀ (p : Parameters) (A : ℕ) (K : ℝ), 1 ≤ K → crFloor p A ≤ K →
    ∀ᶠ d : Dim in atTop, ∀ m b n v R : ℕ, extended d (A+1) m b n v R →
      CRNumbers p d K m n v R

def CRStepRegimeStatement : Prop :=
  ∀ (d : Dim) (A m b n v R : ℕ), extended d A m b n v R →
    extended d (A+1) m b n v R ∧
    extended d (A+1) m b (n+4*m) (v+6*m+1) (R+1)

def CRWideStatement : Prop :=
  ∀ (d : Dim) (A c m b n v R : ℕ), 1 ≤ c → extended d (A+1) m b n v R →
    extended d (crWide A c) m b n v R ∧
    extended d (crWide A c) m b (enlarge c m n) (enlarge c m v) (growRadius c m R)

def CRRoomStatement : Prop :=
  ∀ (c m n v R : ℕ), 4 ≤ m →
    enlarge c m (n+4*m) ≤ enlarge (c+1) m n ∧
    enlarge c m (v+6*m+1) ≤ enlarge (c+1) m v ∧
    growRadius c m (R+1) ≤ growRadius (c+1) m R

variable {d : Dim} {L : Side}

def crCharge (p : Parameters) (B : Finset (Torus d L)) (c : ℕ) (K w' : ℝ)
    (m n v R : ℕ) : ℝ :=
  w' * gSum p d L + crH d K m +
    discrepancy p B (enlarge c m n) (enlarge c m v) (growRadius c m R) / d.val

def CRFitStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c : ℕ) (K : ℝ) (m n v R : ℕ), CRBase p d L → 4 ≤ m → 0 ≤ eta d → eta d ≤ 1 →
    crCharge p B c K (eta d) m n v R ≤ crCharge p B (c+1) K (eta d) m n v R ∧
    crCharge p B c K (eta d) m (n+4*m) (v+6*m+1) (R+1) ≤
      crCharge p B (c+1) K 1 m n v R

def CRMonotoneStatement : Prop := CRRoomStatement → CRFitStatement

def CRFinishStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c : ℕ) (K w' : ℝ) (m n v R : ℕ), CRBase p d L → 4 ≤ m → 1 ≤ K → 0 ≤ w' →
    budget d K m ^ 10 * crCharge p B c K w' m n v R ≤
      comparisonRHS p c (11*K) w' m n v R B

structure CRData (p : Parameters) (d : Dim) (L : Side) (c A : ℕ) (K : ℝ) : Prop where
  base : CRBase p d L
  geo : GeometryStatement
  chain : chainFacts d L
  cpos : 1 ≤ c
  kpos : 1 ≤ K
  nums : ∀ m b n v R : ℕ, extended d (A+1) m b n v R → CRNumbers p d K m n v R
  step : ∀ m b n v R : ℕ, extended d A m b n v R →
    extended d (A+1) m b n v R ∧
    extended d (A+1) m b (n+4*m) (v+6*m+1) (R+1)
  wide : ∀ m b n v R : ℕ, extended d (A+1) m b n v R →
    extended d (crWide A c) m b n v R ∧
    extended d (crWide A c) m b (enlarge c m n) (enlarge c m v) (growRadius c m R)
  iter : ∃ D : ℝ, D ≤ K ∧ iterPin p c D (A+1) d L
  pair : ∃ D : ℝ, D ≤ K ∧ pairingBound p D (crWide A c) d L
  mom : ∃ C : ℝ, C ≤ K ∧ moments p C d L
  scoreB : ∃ C : ℝ, 0 < C ∧ C ≤ K ∧ scoreFacts p C d L
  pins : ∃ C D : ℝ, D ≤ K ∧ ∀ (i : System) (B : Finset (Torus d L)) (m n : ℕ),
    regime d (A+1) m B.card n → pinSumFacts p C D i B (A+1) m n

def CRPrepareStatement : Prop :=
  PinnedPairingStatement → OddIterationStatement → MomentBoundStatement →
  LocalChainStatement → ExchangeScoreStatement → PinSeriesStatement →
  AuxKernelStatement → GeometryStatement →
    ∀ p : Parameters, ∃ c : ℕ, 1 ≤ c ∧ ∀ A : ℕ, 1 ≤ A →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side, CRData p d L c A K

end Parisi
