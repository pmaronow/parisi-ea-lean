module
public import Parisi.GuerraFinite.Statements.Marks

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Cascade Contracts

variable {r : ℕ}

def gfScalar (m : Fin r → ℝ) (d : Fin (r+1) → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  smooth 0 (d 0) (gfRoll r m (gfGap d) f)

def gfExtra (p : Parameters) (q : Fin (r+1) → UnitQ) : ℝ := p.t * (1 - gfTop q) / 2

def gfPenalty (p : Parameters) (ν : OrderLaw) (q : Fin (r+1) → UnitQ) : ℝ :=
  p.t / 4 * (gfTop q ^ 2 - moment ν 2)

def gfIndicator (q : Fin (r+1) → UnitQ) (d : Fin (r+1) → ℝ) (x : UnitQ) : ℝ :=
  ∑ j : Fin r, if x ≤ q j.castSucc then gfGap d j else 0

def GFAffineStepStatement : Prop :=
  ∀ (θ s c x : ℝ), 0 ≤ s → smooth θ s (fun u => u + c) x = x + (c + θ * s / 2)

def GFAffineRollStatement : Prop :=
  ∀ (r : ℕ) (m v : Fin r → ℝ), (∀ i, 0 ≤ v i) →
    gfRoll r m v id = fun x => x + ∑ i, m i * v i / 2

def GFCdfIntegralStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ) (d : Fin (r+1) → ℝ),
    Integrable (gfIndicator q d) ν.toMeasure ∧
    (∑ j, levels ν q j * gfGap d j) = ∫ x, gfIndicator q d x ∂ν.toMeasure

def GFIndicatorValueStatement : Prop :=
  GFTelescopeStatement → ∀ (r : ℕ) (q : Fin (r+1) → UnitQ) (d : Fin (r+1) → ℝ),
    StrictMono q → ∀ k, gfIndicator q d (q k) = d (Fin.last r) - d k

def GFMomentIntegralStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (a : ℝ),
    (∫ x : UnitQ, (a - p.t * x.val ^ 2 / 2) ∂ν.toMeasure) = a - p.t * moment ν 2 / 2

def GFLinearValueStatement : Prop :=
  ∀ (r : ℕ) (p : Parameters) (ν : OrderLaw) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
    gfScalar (levels ν q) (gfY p q) id 0 = gfPenalty p ν q

def GFTopMassStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
    ν.toMeasure.real (Iic (q (Fin.last r))) = 1

def GFListGridStatement : Prop :=
  FiniteRecursionStatement → ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ)
    (q : Fin (r+1) → UnitQ), AtomicGrid ν q → phi p ν = gridPhi p ν (List.ofFn q)

def GFGridFoldStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ),
    gridPhi p ν (List.ofFn q) =
      gfScalar (levels ν q) (gfZ p q)
        (smooth (ν.toMeasure.real (Iic (q (Fin.last r)))) (p.t * (1 - gfTop q)) terminal)

def GFRollShiftStatement : Prop :=
  ScalarSmoothingStatement → GFRollLipStatement →
  ∀ (r : ℕ) (m v : Fin r → ℝ) (f : ℝ → ℝ) (c : ℝ), ValidLevels m →
    (∀ j, 0 ≤ v j) → LipschitzWith 1 f →
    gfRoll r m v (fun x => f x + c) = fun x => gfRoll r m v f x + c

def GFGridValueStatement : Prop :=
  FiniteRecursionStatement → ScalarSmoothingStatement →
  ∀ (r : ℕ) (p : Parameters) (ν : OrderLaw) (q : Fin (r+1) → UnitQ),
    AtomicGrid ν q → ValidLevels (levels ν q) → ∀ h : ℝ,
      gfScalar (levels ν q) (gfZ p q) terminal h = phi p ν h - gfExtra p q

end Parisi
