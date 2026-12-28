module
public import Parisi.Local.Profile
public import Parisi.Cascade.Data

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade

abbrev lowerBlockLog (n : ℕ) (h : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log ((∑ i, 2 * Real.cosh (h + y i)) / n)

abbrev lowerBlockAverage {C : ℝ} (p : Parameters) (n : ℕ) (h : ℝ)
    (R : Overlaps C) : ℝ :=
  ∫ y, lowerBlockLog n h y ∂blockNormal p R n

def LowerTerminalStatement : Prop :=
  ∀ h, 0 < terminal h ∧ terminal h ≤ Real.log 2 + |h|

def LowerBlockGrowthStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ h,
    Continuous (lowerBlockLog n h) ∧
    ∀ y, ‖lowerBlockLog n h y‖ ≤ Real.log 2 + |h| + ‖y‖

def LowerKernelStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ),
    Measurable (fun R : Overlaps C => blockNormal p R n)

def LowerBlockDataStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ), 0 < n →
    Measurable (fun R : Overlaps C => blockNormal p R n) ∧
      ∀ (R : Overlaps C) h, Integrable (lowerBlockLog n h) (blockNormal p R n)

def LowerBlockEqualityStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (n : ℕ) (R : Arr),
    blockNormal p (enclose C R) n = blockNormal p R n

def LowerBlockChangeStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (P : Law Arr) (n : ℕ) (h : ℝ), 0 < n →
    IsClosedEmbedding (enclose C) →
    (∀ R, blockNormal p (enclose C R) n = blockNormal p R n) →
    0 < cavityN p P n h →
      Integrable (lowerBlockAverage p n h) P.toMeasure ∧
      Integrable (lowerBlockAverage p n h) (P.map (enclose C)).toMeasure ∧
      cavityN p (P.map (enclose C)) n h = cavityN p P n h

def LowerEventuallyBlocksStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (ν : OrderLaw) (h : ℝ), ∀ᶠ n in atTop,
    (∀ R : Arr, Integrable (lowerBlockLog n h) (blockNormal p R n)) ∧
    (∀ R : Overlaps C.val, Integrable (lowerBlockLog n h) (blockNormal p R n)) ∧
    Integrable (lowerBlockAverage p n h) (rpc ν).toMeasure ∧
    Integrable (lowerBlockAverage p n h) (enclosed C ν).toMeasure ∧
    cavityN p (enclosed C ν) n h = cavityN p (rpc ν) n h

def LowerEnclosedValueStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (ν : OrderLaw) (h : ℝ),
    cavityI p (enclosed C ν) h = phi p ν h

end Parisi
