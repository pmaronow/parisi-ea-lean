module
public import Parisi.AuxLevel.Statements.Derivatives

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial
variable {d : Dim} {L : Side}

def alValid (d : Dim) (k j : ℕ) : Prop :=
  k ∈ Finset.Icc 1 (depth d) ∧ (j+1 = k ∨ j = k)

def alCancel (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ j (σ : ALSpin d L) (z : ALInput d L) (v : Vec d L),
    (∑ x, alF p j σ x z * v x) = ip (psiLevel p j z σ) (act (centered d L) (signedVec σ v))

def ALCancelStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), SpectrumFacts d L → alCancel p d L

def alTerminal (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ j (σ : ALSpin d L) (z : ALInput d L), (∑ x, alF p j σ x z * sign (σ x)) = 0

def ALTerminalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), SpectrumFacts d L → alCancel p d L → alTerminal p d L

def alScoreDiff (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k ≤ depth d, ∀ (σ : ALSpin d L) x z,
    alScore p k σ x z - alScore p (k+1) σ x z =
      (if k = depth d then Real.sqrt (delta d) * sign (σ x) else 0) -
      Real.sqrt (delta d) / levels d * levelGradient p z k x

def ALScoreDiffStatement : Prop := ∀ p d L, alScoreDiff p d L

def alDiv (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k j, alValid d k j → ∀ (σ : ALSpin d L) z,
    (∑ x, (alFDer p j k σ x z - alFDer p j (k+1) σ x z)) =
      (if j = k then Real.sqrt (delta d) else 0) * alHess p k z σ

def ALDivStatement : Prop := ∀ p d L, alDiv p d L

def alSignedScore (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k ≤ depth d, ∀ j (σ : ALSpin d L) z,
    (∑ x, alF p j σ x z * (alScore p k σ x z - alScore p (k+1) σ x z)) =
      -(Real.sqrt (delta d) / levels d) * alCross p j k z σ

def ALSignedScoreStatement : Prop :=
  ∀ p d L, alCancel p d L → alTerminal p d L → alScoreDiff p d L → alSignedScore p d L

def alBalance (p : Parameters) (k j : ℕ) : ALTest d L := fun z σ =>
  1 * alNoise p j k z σ + (Real.sqrt (delta d) / levels d) * alCross p j k z σ +
  (-(if j = k then Real.sqrt (delta d) else 0)) * alHess p k z σ

def alCollapsed (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k j, alValid d k j → ∀ (σ : ALSpin d L) z,
    (∑ x, (alResidual p j k σ x z - alResidual p j (k+1) σ x z)) =
      Real.exp (alLog p σ z) * alBalance p k j z σ

def ALCollapseStatement : Prop :=
  ∀ p d L, alCancel p d L → alDiv p d L → alSignedScore p d L → alCollapsed p d L

def alZeroBalance (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k j, alValid d k j →
    pathMean p 1 (alBalance (d := d) (L := L) p k j) = 0

def ALZeroBalanceStatement : Prop :=
  ∀ p d L, alSlots p d L → alCollapsed p d L → alZeroBalance p d L

def ALDivideStatement : Prop :=
  ∀ (c r u v t : ℝ) (j k : ℕ), 0 < c →
    1 * u + (c / r) * v + (-(if j = k then c else 0)) * t = 0 →
    (if j = k then t else 0) = v / r + u / c

def ALDeterministicStatement : Prop :=
  ∀ p d L, SpectrumFacts d L → alCollapsed p d L

end Parisi
