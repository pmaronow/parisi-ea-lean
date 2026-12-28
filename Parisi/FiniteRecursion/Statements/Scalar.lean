module
public import Parisi.FiniteRecursion.Statements.Experiment
public import Parisi.Vendor.Scalar.SKMB.FRSB.ConstantMassEvolution
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridPenalty

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

open scoped Interval

def value (p : Parameters) (ν : OrderLaw) (s h : ℝ) : ℝ :=
  Real.log 2 + Paper.parisiPotential (Real.sqrt p.t) ν (s,h)

def initialValue (p : Parameters) (ν : OrderLaw) : ℝ → ℝ := value p ν 0

def cumulative (ν : OrderLaw) (s : ℝ) : ℝ :=
  ν.toMeasure.real {x | x.val ≤ s}

def penalty (ν : OrderLaw) : ℝ := ∫ s in (0 : ℝ)..1, s * cumulative ν s

def ScalarWeakStatement : Prop :=
  ∀ (p : Parameters) (h : ℝ), Continuous (fun ν => initialValue p ν h)

def PenaltyStatement : Prop :=
  Continuous penalty ∧ ∀ ν : OrderLaw,
    IntervalIntegrable (fun s => s * cumulative ν s) volume 0 1 ∧
    penalty ν = (1 - moment ν 2) / 2

def ScalarTerminalStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw), value p ν 1 = terminal

def SupportFiniteStatement : Prop :=
  ∀ ν : OrderLaw, finiteLaw ν → ν.toMeasure.support.Finite

def ShiftedStepStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
  ∀ (m v : ℝ), 0 ≤ v → ∀ h : ℝ,
    smooth m v (value p ν s) h = Real.log 2 +
      ColeHopfFoundation.ProbabilityTheory.coleHopf m v.toNNReal
        (fun y => Paper.parisiPotential (Real.sqrt p.t) ν (s,y)) h

def ScalarCellStatement : Prop :=
  SupportFiniteStatement → ShiftedStepStatement →
  ∀ (p : Parameters) (ν : OrderLaw), finiteLaw ν →
    ∀ (l u m : ℝ), 0 ≤ l → l ≤ u → u ≤ 1 →
      (∀ s ∈ Ico l u, cumulative ν s = m) →
      value p ν l = smooth m (p.t * (u-l)) (value p ν u)

def suffix (p : Parameters) (ν : OrderLaw) (L : List UnitQ) : ℝ × (ℝ → ℝ) :=
  L.foldr (fun q z =>
    (q.val, smooth (ν.toMeasure.real (Iic q)) (p.t * (z.1 - q.val)) z.2)) (1, terminal)

def NoMassStatement : Prop :=
  ∀ (ν : OrderLaw) (l u : ℝ),
    (∀ᵐ y ∂ν.toMeasure, y.val ≤ l ∨ u ≤ y.val) →
    ∀ s ∈ Ico l u, cumulative ν s = cumulative ν l

def FirstGapStatement : Prop :=
  ∀ (ν : OrderLaw) (u : ℝ), (∀ᵐ y ∂ν.toMeasure, u ≤ y.val) →
    ∀ s ∈ Ico (0 : ℝ) u, cumulative ν s = 0

def CellRuleStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw), finiteLaw ν →
    ∀ (l u m : ℝ), 0 ≤ l → l ≤ u → u ≤ 1 →
      (∀ s ∈ Ico l u, cumulative ν s = m) →
      value p ν l = smooth m (p.t * (u-l)) (value p ν u)

def SuffixStatement : Prop :=
  ScalarTerminalStatement → CellRuleStatement → NoMassStatement →
  ∀ (p : Parameters) (ν : OrderLaw), finiteLaw ν →
    ∀ L : List UnitQ, L.Pairwise (· < ·) →
      (∀ᵐ y ∂ν.toMeasure, y.val < (suffix p ν L).1 ∨ y ∈ L) →
      (suffix p ν L).2 = value p ν (suffix p ν L).1

def ListStartStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (L : List UnitQ), L.Pairwise (· < ·) →
    (∀ᵐ y ∂ν.toMeasure, y ∈ L) →
    finiteLaw ν ∧ (suffix p ν L).1 ∈ Icc (0 : ℝ) 1 ∧
      ∀ᵐ y ∂ν.toMeasure, (suffix p ν L).1 ≤ y.val

def ScalarExtensionStatement : Prop :=
  ∀ p : Parameters, ExtendsRecursion p (initialValue p)

def AtomGapsStatement : Prop :=
  NoMassStatement → FirstGapStatement →
  ∀ (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
    finiteLaw ν ∧
    (∀ s ∈ Ico (0 : ℝ) (q 0).val, cumulative ν s = 0) ∧
    (∀ i : Fin r, ∀ s ∈ Ico (q i.castSucc).val (q i.succ).val,
      cumulative ν s = levels ν q i) ∧
    ∀ s ∈ Ico (q (Fin.last r)).val (1 : ℝ), cumulative ν s = 1

def AtomStepsStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
    initialValue p ν = smooth 0 (rootVar p q) (value p ν (q 0).val) ∧
    (∀ i : Fin r, value p ν (q i.castSucc).val =
      smooth (levels ν q i) (gaps p q i) (value p ν (q i.succ).val)) ∧
    value p ν (q (Fin.last r)).val = fun x => terminal x + lastVar p q / 2

end Parisi.FiniteRecursion
