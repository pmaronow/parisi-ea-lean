module
public import Parisi.Typical.Statements.Empirical
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts

namespace Typical

def unitGram {c : ℝ} (P : Law (Overlaps c)) : Prop :=
  GramLaw P ∧ (∀ᵐ R ∂P.toMeasure, ∀ a, (R a a).val = 1)

def diagLoss {c : ℝ} (a : ℕ) (P : Law (Overlaps c)) : ℝ :=
  ∫ R, |(R a a).val - 1| ∂P.toMeasure

def shrink {c : ℝ} (R : Overlaps c) : Arr := fun i j => signed (R i j).val

def reduced {c : ℝ} (P : Law (Overlaps c)) : Law Arr := P.map shrink

def bounded {c : ℝ} (P : Law (Overlaps c)) : Prop :=
  ∀ᵐ R ∂P.toMeasure, ∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1

end Typical
open Typical

def TypicalGramArraysStatement : Prop :=
  ∀ c : ℝ, IsClosed {R : Overlaps c | Gram R}

def TypicalConcentrationStatement : Prop :=
  ∀ (c : ℝ) (s : Set (Overlaps c)), IsClosed s →
    IsClosed {P : Law (Overlaps c) | ∀ᵐ R ∂P.toMeasure, R ∈ s}

def TypicalPermutationStatement : Prop :=
  ∀ c : ℝ, IsClosed {P : Law (Overlaps c) |
    ∀ e : Equiv.Perm ℕ, P.map (fun R i j => R (e i) (e j)) = P}

def TypicalGramClosedStatement : Prop :=
  ∀ C : Radius, IsClosed {x : Cloud C | GramLaw x.1 ∧ GramLaw x.2}

def TypicalRowBoundStatement : Prop :=
  ∀ D : System, 0 ≤ mean (fun i => |row D.K i - 1|) ∧
    mean (fun i => |row D.K i - 1|) ≤ Real.sqrt (defect D.K)

def TypicalRowLimitStatement : Prop :=
  ∀ (C : Radius) (D : ℕ → System), regular C D →
    Tendsto (fun n => mean (fun i => |row (D n).K i - 1|)) atTop (𝓝 0)

def TypicalDiagTestStatement : Prop :=
  ∀ (c : ℝ) (a : ℕ), Continuous (diagLoss (c := c) a) ∧
    (∀ P : Law (Overlaps c), 0 ≤ diagLoss a P) ∧
    ∀ (P : Law (Overlaps c)) (r : ℝ), (∀ᵐ R ∂P.toMeasure, (R a a).val = r) →
      diagLoss a P = |r - 1|

def TypicalDiagZeroStatement : Prop :=
  ∀ (c : ℝ) (P : Law (Overlaps c)), (∀ a, diagLoss a P = 0) →
    ∀ᵐ R ∂P.toMeasure, ∀ a, (R a a).val = 1

def TypicalDiagonalStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    regular C D → vanishes p C D Θ →
    ∀ π : Cloud C → Law (Overlaps C.val), Continuous π →
      (∀ n i, ∀ᵐ R ∂(π (vertex p C (D n) i)).toMeasure, ∀ a, (R a a).val = row (D n).K i) →
      ∀ x ∈ Θ.toMeasure.support, ∀ᵐ R ∂(π x).toMeasure, ∀ a, (R a a).val = 1

def TypicalGeometryStatement : Prop :=
  ProfileStatement → WeakLawsStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
      regular C D → limit p C D Θ →
      ∀ x ∈ Θ.toMeasure.support, unitGram x.1 ∧ unitGram x.2

def TypicalTwoFormStatement : Prop :=
  ∀ (c : ℝ) (R : Overlaps c), Gram R → (∀ a, (R a a).val = 1) →
    ∀ (i j : ℕ) (s : ℝ), 0 ≤ 1 + 2 * s * (R i j).val + s ^ 2

def TypicalBoundedStatement : Prop :=
  ∀ (c : ℝ) (P : Law (Overlaps c)), unitGram P → bounded P

def TypicalClipStatement : Prop :=
  ∀ C : Radius, Continuous (shrink (c := C.val)) ∧ Continuous (enclose C) ∧
    (∀ R : Arr, ∀ i j, (enclose C R i j).val = (R i j).val) ∧
    (∀ R : Overlaps C.val, (∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ i j, (shrink R i j).val = (R i j).val)

def TypicalReencloseStatement : Prop :=
  ∀ (C : Radius) (P : Law (Overlaps C.val)), bounded P →
    Continuous (shrink (c := C.val)) → Continuous (enclose C) →
    (∀ R : Arr, ∀ i j, (enclose C R i j).val = (R i j).val) →
    (∀ R : Overlaps C.val, (∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ i j, (shrink R i j).val = (R i j).val) →
    P = (reduced P).map (enclose C)

def TypicalReducedGramStatement : Prop :=
  ∀ (C : Radius) (P : Law (Overlaps C.val)), unitGram P → bounded P →
    Continuous (shrink (c := C.val)) → IsClosed {R : Arr | Gram R} →
    (∀ R : Overlaps C.val, (∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ i j, (shrink R i j).val = (R i j).val) →
    (∀ᵐ R ∂(reduced P).toMeasure, Gram R) ∧
    (∀ᵐ R ∂(reduced P).toMeasure, ∀ a, (R a a).val = 1)

def TypicalReducedPermStatement : Prop :=
  ∀ (c : ℝ) (P : Law (Overlaps c)), GramLaw P → Continuous (shrink (c := c)) →
    ∀ e : Equiv.Perm ℕ, (reduced P).map (fun R i j => R (e i) (e j)) = reduced P

def TypicalUnitStatement : Prop :=
  ∀ (C : Radius) (P : Law (Overlaps C.val)), unitGram P →
    unitGram (reduced P) ∧ P = (reduced P).map (enclose C)

end Parisi
