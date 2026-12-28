module
public import Parisi.Regression.Statements.Transfer

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {V : Type} {C : Radius}

def regSpinMean [Fintype V] [DecidableEq V] (a : Noise V) (T : RegSample V → ℂ) :=
  ∫ x, T x.2 ∂regQ a

def regTestAt (T : RegSample V → ℂ) (G : Law (Spin V)) :=
  ∫ τ, T τ ∂(replicas G).toMeasure

def regBounded {X : Type} [MeasurableSpace X] (T : X → ℂ) (M : ℝ) : Prop :=
  Measurable T ∧ 0 ≤ M ∧ ∀ x, ‖T x‖ ≤ M

def regFieldTest (p : Parameters) (s : RegSite C) (T : RegSample s.U → ℂ) (h : s.U → ℝ) :=
  ∫ d, regTestAt T (regPhysical p s (d,h,0)) ∂(iid (Edge s.U)).toMeasure

def regScaled (v : V → ℝ) (f : (V → ℝ) → ℂ) :=
  ∫ z, f (fun j => Real.sqrt (v j) * z j) ∂(iid V).toMeasure

def regWith (p : Parameters) (s : RegSite C) (v : s.U → ℝ) : Noise s.U :=
  Sum.elim (fun j => Real.sqrt (v j)) (fun e => regPlain p s (Sum.inr e))

def regShiftCost (p : Parameters) (M : ℝ) := 2 * M / p.γ * p.t

def regComparison (p : Parameters) (s : RegSite C) : Prop :=
  ∀ (T : RegSample s.U → ℂ) (M : ℝ), regBounded T M →
    ‖regSpinMean (regShift p s) T - regSpinMean (regPlain p s) T‖ ≤
      regShiftCost p M * Real.sqrt (regB s)

def RegTestAtStatement : Prop :=
  ReplicasStatement → ∀ (V : Type) (T : RegSample V → ℂ) (M : ℝ),
    regBounded T M → regBounded (regTestAt T) M

def RegFieldTestStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (T : RegSample s.U → ℂ) (M : ℝ),
    Measurable (regPhysical p s) → regBounded (regTestAt T) M →
      regBounded (regFieldTest p s T) M

def RegFieldSplitStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (v : s.U → ℝ)
    (T : RegSample s.U → ℂ) (M : ℝ), regBounded T M → regBounded (regTestAt T) M →
    Measurable (regPhysical p s) → regSplit s.U (Edge s.U) →
    regSampling (iid (Features s.U)).toMeasure (regG (regWith p s v)) →
    regSpinMean (regWith p s v) T = regScaled v (regFieldTest p s T)

def RegComplexShiftStatement : Prop :=
  ShiftedFieldsStatement → ∀ (V : Type) [Fintype V] (γ : ℝ) (v : V → ℝ),
    0 < γ → (∀ j, 0 ≤ v j) →
    ∀ (f : (V → ℝ) → ℂ) (M : ℝ), regBounded f M →
    ‖regScaled (fun j => γ + v j) f - regScaled (fun _ => γ) f‖ ≤
      2 * M / γ * Real.sqrt (sqNorm v)

def RegComparisonStatement : Prop :=
  ReplicasStatement → ShiftedFieldsStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C), regComparison p s

end Parisi
