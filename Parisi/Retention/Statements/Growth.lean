module
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open Filter Topology
namespace Parisi
open Local Contracts

def retentionRowDefectStatement : Prop :=
  ∀ X : System, |mean (row X.K) - 1| ≤ Real.sqrt (defect X.K)

def retentionRowThinStatement : Prop :=
  ∀ X : System, mean (row X.K) ^ 2 ≤ (Fintype.card X.V : ℝ) * thin X.K

def retentionRowLimitStatement : Prop :=
  ∀ D : ℕ → System, Tendsto (fun n => defect (D n).K) atTop (𝓝 0) →
    Tendsto (fun n => mean (row (D n).K)) atTop (𝓝 1)

def retentionSizeCriterionStatement : Prop :=
  ∀ (N : ℕ → ℕ) (r b : ℕ → ℝ),
    Tendsto r atTop (𝓝 1) → Tendsto b atTop (𝓝 0) →
    (∀ n, r n ^ 2 ≤ (N n : ℝ) * b n) → Tendsto N atTop atTop

def retentionGrowthStatement : Prop :=
  ∀ D : ℕ → System,
    Tendsto (fun n => defect (D n).K) atTop (𝓝 0) →
    Tendsto (fun n => thin (D n).K) atTop (𝓝 0) →
    Tendsto (fun n => Fintype.card (D n).V) atTop atTop

def retentionBadSystemsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (ε : ℝ),
    (∀ τ : ℝ, 0 < τ → ∃ X : System,
      (∀ i, row X.K i ≤ C.val) ∧ thin X.K + defect X.K ≤ τ ∧
      increment p X.K ≤ optimum p - ε) →
    ∃ D : ℕ → System, (∀ n i, row (D n).K i ≤ C.val) ∧
      Tendsto (fun n => defect (D n).K) atTop (𝓝 0) ∧
      Tendsto (fun n => thin (D n).K) atTop (𝓝 0) ∧
      ∀ n, increment p (D n).K ≤ optimum p - ε

def retentionExclusionStatement : Prop :=
  LowerStatement → ∀ (p : Parameters) (C : Radius) (ε : ℝ), 0 < ε →
    ¬ (∀ τ : ℝ, 0 < τ → ∃ X : System,
      (∀ i, row X.K i ≤ C.val) ∧ thin X.K + defect X.K ≤ τ ∧
      increment p X.K ≤ optimum p - ε)

end Parisi
