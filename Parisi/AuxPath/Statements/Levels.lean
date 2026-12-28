module
public import Parisi.AuxPath.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Parisi
open Spatial
namespace AuxPath
variable {d : Dim} {L : Side}

def site (x : Torus d L) (σ : Cube d L) : ℝ := sign (σ x)
def pair (x y : Torus d L) (σ : Cube d L) : ℝ := site x σ * site y σ
def direction (v : Vec d L) (σ : Cube d L) : ℝ := ∑ i, v i * site i σ

def prefixMean (H B : Cube d L → ℝ) (k : ℕ) (w : Spatial.Path d L) : ℝ :=
  dOne H B (depth d - k) (pathAt w k)

def prefixCurv (H B : Cube d L → ℝ) (k : ℕ) (w : Spatial.Path d L) : ℝ :=
  dTwo H B (depth d - k) (pathAt w k)

def levelIDs (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k ≤ depth d, ∀ z : Inputs d L → ℝ,
    let H := profileEnergy p (torusK d L) (noisePart z)
    (∀ i, levelGradient p z k i = prefixMean H (site i) k (pathPart z)) ∧
    (∀ i l, levelSpinPair p z k i l = prefixMean H (pair i l) k (pathPart z)) ∧
    ∀ v, ip v (act (levelHessian p z k) v) = prefixCurv H (direction v) k (pathPart z)

def levelBounds (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k ≤ depth d, ∀ z : Inputs d L → ℝ,
    (∀ i, |levelGradient p z k i| ≤ 1) ∧
    (∀ v : Vec d L, 0 ≤ ip v (act (levelCov p z k) v) ∧
      ((k : ℝ) + 1) / levels d * ip v (act (levelCov p z k) v)
        ≤ ip v (act (levelHessian p z k) v)) ∧
    ∀ σ, projectedTrace σ (levelCov p z k) ≤ Fintype.card (Torus d L)

end AuxPath
open AuxPath

def auxPathMoveStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (v : Vec d L) (j : ℕ) (x : Vec d L),
    spinLine H (direction v) j x = fun t : ℝ => backward H 1 j (x + t • v)

def auxPathLineStatement : Prop :=
  ∀ (d : Dim) (L : Side) (f : Vec d L → ℝ), ContDiff ℝ ∞ f → ∀ x v,
    let g := fun t : ℝ => f (x + t • v)
    deriv g 0 = fderiv ℝ f x v ∧ deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) x v v

def auxPathBasisStatement : Prop :=
  ∀ (d : Dim) (L : Side) (A : Vec d L →L[ℝ] Vec d L →L[ℝ] ℝ) (v : Vec d L),
    ip v (act (fun x y => A (Pi.single y 1) (Pi.single x 1)) v) = A v v

def auxPathLevelIDsStatement : Prop :=
  auxPathMoveStatement → auxPathLineStatement → auxPathBasisStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side),
    (∀ k ≤ depth d, ∀ z : Inputs d L → ℝ, ContDiff ℝ ∞ (levelFun p z 1 k)) →
    levelIDs p d L

def auxPathVarianceFormStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (j : ℕ) (x : Vec d L),
    firstLaw H j x → ∀ v : Vec d L, varianceAt H (direction v) j x =
      ip v (act (fun i l => dOne H (pair i l) j x - dOne H (site i) j x *
        dOne H (site l) j x) v)

def auxPathLevelFormStatement : Prop :=
  auxPathVarianceFormStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), scalarFacts d L → levelIDs p d L →
    ∀ k ≤ depth d, ∀ z : Inputs d L → ℝ,
      (∀ i, |levelGradient p z k i| ≤ 1) ∧
      (∀ v : Vec d L, 0 ≤ ip v (act (levelCov p z k) v) ∧
        ((k : ℝ) + 1) / levels d * ip v (act (levelCov p z k) v)
          ≤ ip v (act (levelHessian p z k) v)) ∧
      (∀ i, levelCov p z k i i ≤ 1)

def auxPathComplementStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L → ∀ (M : Mat d L) (σ : Cube d L),
    let A := fun i l => identity d L i l - centered d L i l
    (∑ i, M i i) - projectedTrace σ M =
      ∑ i, ip (signedVec σ (A i)) (act M (signedVec σ (A i)))

def auxPathTraceBoundStatement : Prop :=
  auxPathComplementStatement →
  ∀ (d : Dim) (L : Side), SpectrumFacts d L → ∀ M : Mat d L,
    (∀ v, 0 ≤ ip v (act M v)) → (∀ i, M i i ≤ 1) →
    ∀ σ, projectedTrace σ M ≤ Fintype.card (Torus d L)

def auxPathLevelsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), scalarFacts d L → SpectrumFacts d L →
    (∀ k ≤ depth d, ∀ z : Inputs d L → ℝ, ContDiff ℝ ∞ (levelFun p z 1 k)) →
    levelIDs p d L ∧ levelBounds p d L

end Parisi
