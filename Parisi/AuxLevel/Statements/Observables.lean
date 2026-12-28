module
public import Parisi.AuxLevel.Statements.Gaussian

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial
variable {d : Dim} {L : Side}

def alSquare (p : Parameters) (j : ℕ) : ALTest d L := fun z σ => sizeSq (psiLevel p j z σ)
def alCross (p : Parameters) (j k : ℕ) : ALTest d L :=
  fun z σ => ip (psiLevel p j z σ) (psiLevel p k z σ)
def alNoise (p : Parameters) (j k : ℕ) : ALTest d L :=
  fun z σ => ip (psiLevel p j z σ) (projectedDifference k z σ)
def alNoiseSq (k : ℕ) : ALTest d L := fun z σ => sizeSq (projectedDifference k z σ)
def alHess (p : Parameters) (k : ℕ) : ALTest d L :=
  fun z σ => projectedTrace σ (levelHessian p z k)
def alCov (p : Parameters) (k : ℕ) : ALTest d L :=
  fun z σ => projectedTrace σ (levelCov p z k)
def alEdge (p : Parameters) (j : ℕ) : ALTest d L :=
  fun z _ => sizeSq (levelGradient p z (j+1) - levelGradient p z j)

def alVecBound (F : ALInput d L → Vec d L) : Prop :=
  (∀ i, Measurable (fun z => F z i)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ z, sizeSq (F z) ≤ C * (1 + ‖z‖)^2

def ALProductSmallStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F G : ALInput d L → Vec d L), alVecBound F → alVecBound G →
    alSmall (fun z => ip (F z) (G z))

def ALPsiNormStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → SpectrumFacts d L →
    ∀ j ≤ depth d, ∀ (z : ALInput d L) σ, sizeSq (psiLevel p j z σ) ≤ alN d L

def ALPsiVecStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alRegular p d L →
    ∀ j ≤ depth d, (∀ (z : ALInput d L) σ, sizeSq (psiLevel p j z σ) ≤ alN d L) →
    ∀ σ : ALSpin d L, alVecBound (fun z => psiLevel p j z σ)

def ALIncrementVecStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L → ∀ (k : ℕ) (σ : ALSpin d L),
    alVecBound (fun z => projectedDifference k z σ)

def ALEdgeVecStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alRegular p d L →
    ∀ j < depth d, alVecBound
      (fun z : ALInput d L => levelGradient p z (j+1) - levelGradient p z j)

def alRow (σ : ALSpin d L) (x : Torus d L) : Vec d L :=
  signedVec σ (centered d L x)

def alTraceRule (d : Dim) (L : Side) : Prop :=
  ∀ (σ : ALSpin d L) (M : Mat d L), projectedTrace σ M =
    ∑ x, ip (alRow σ x) (act M (alRow σ x))

def ALTraceRowStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L → alTraceRule d L

def alTraceOrder (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k ≤ depth d, ∀ (z : ALInput d L) σ,
    0 ≤ alCov p k z σ ∧ alCov p k z σ ≤ levels d * alHess p k z σ

def ALTraceOrderStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alTraceRule d L →
    alTraceOrder p d L

def ALCovSmallStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alRegular p d L →
    alTraceOrder p d L → ∀ k ≤ depth d, ∀ σ : ALSpin d L, alSmall (fun z => alCov p k z σ)

def ALHessSmallStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alRegular p d L →
    ∀ k ≤ depth d, ∀ σ : ALSpin d L, alSmall (fun z => alHess p k z σ)

structure ALIntegrals (p : Parameters) (d : Dim) (L : Side) : Prop where
  one : alInt p (fun (_ : ALInput d L) _ => 1)
  square : ∀ j ≤ depth d, alInt (d := d) (L := L) p (alSquare p j)
  cross : ∀ j ≤ depth d, ∀ k ≤ depth d, alInt (d := d) (L := L) p (alCross p j k)
  noise : ∀ j ≤ depth d, ∀ k, alInt (d := d) (L := L) p (alNoise p j k)
  noiseSq : ∀ k, alInt (d := d) (L := L) p (alNoiseSq k)
  hess : ∀ k ≤ depth d, alInt (d := d) (L := L) p (alHess p k)
  cov : ∀ k ≤ depth d, alInt (d := d) (L := L) p (alCov p k)
  edge : ∀ j < depth d, alInt (d := d) (L := L) p (alEdge p j)

def ALIntegralsStatement : Prop :=
  ALMomentsStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    pathFacts p d L → SpectrumFacts d L → ALIntegrals p d L

end Parisi
