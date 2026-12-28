module
public import Parisi.AuxLevel.Statements.Observables

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Parisi
open Spatial
variable {d : Dim} {L : Side}

def alIndex (i : Fin (depth d)) (x : Torus d L) : Inputs d L := .inr (i,x)

def alAt (z : ALInput d L) (i : Fin (depth d)) (x : Torus d L) (t : ℝ) : ALInput d L :=
  Function.update z (alIndex i x) t

def alF (p : Parameters) (j : ℕ) (σ : ALSpin d L) (x : Torus d L) (z : ALInput d L) : ℝ :=
  sign (σ x) * psiLevel p j z σ x

def alRowH (p : Parameters) (j : ℕ) (σ : ALSpin d L) (x : Torus d L) (z : ALInput d L) : ℝ :=
  ∑ y, centered d L x y * sign (σ y) * levelHessian p z j y x * sign (σ x)

def alFDer (p : Parameters) (j b : ℕ) (σ : ALSpin d L) (x : Torus d L) (z : ALInput d L) : ℝ :=
  if b ≤ j then Real.sqrt (delta d) * alRowH p j σ x z else 0

def alScore (p : Parameters) (b : ℕ) (σ : ALSpin d L) (x : Torus d L) (z : ALInput d L) : ℝ :=
  (if b ≤ depth d then Real.sqrt (delta d) * sign (σ x) else 0) -
  Real.sqrt (delta d) / levels d *
    ∑ m ∈ Finset.range (levels d), if b ≤ m then levelGradient p z m x else 0

def alMultiplier (p : Parameters) (j b : ℕ) (σ : ALSpin d L) (x : Torus d L)
    (z : ALInput d L) : ℝ :=
  alFDer p j b σ x z + alF p j σ x z * alScore p b σ x z

def alResidual (p : Parameters) (j b : ℕ) (σ : ALSpin d L) (x : Torus d L)
    (z : ALInput d L) : ℝ :=
  Real.exp (alLog p σ z) * (alF p j σ x z * increment (pathPart z) b x -
    alMultiplier p j b σ x z)

def alPosition (d : Dim) (L : Side) : Prop :=
  ∀ (z : ALInput d L) i x m, ∀ t : ℝ,
    noisePart (alAt z i x t) = noisePart z ∧
    pathAt (pathPart (alAt z i x t)) m =
      pathAt (pathPart z) m +
        (if i.val+1 ≤ m then Real.sqrt (delta d) * (t - z (alIndex i x)) else 0) •
          Pi.single x (1 : ℝ)

def ALPositionStatement : Prop := ∀ d L, alPosition d L

def alValueDiff (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (z : ALInput d L) i x m, m ≤ depth d → ∀ t,
    let v := alAt z i x
    HasDerivAt (fun u => levelFun p (v u) 1 m (pathAt (pathPart (v u)) m))
      (if i.val+1 ≤ m then Real.sqrt (delta d) * levelGradient p (v t) m x else 0) t

def ALValueDiffStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alPosition d L → alValueDiff p d L

def alGradDiff (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (z : ALInput d L) i x m, m ≤ depth d → ∀ y,
    ContDiff ℝ 1 (fun t => levelGradient p (alAt z i x t) m y) ∧
    ∀ t, HasDerivAt (fun u => levelGradient p (alAt z i x u) m y)
      (if i.val+1 ≤ m then Real.sqrt (delta d) * levelHessian p (alAt z i x t) m y x else 0) t

def ALGradDiffStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alPosition d L → alGradDiff p d L

def alLogDiff (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (z : ALInput d L) i x σ, ContDiff ℝ 1 (fun t => alLog p σ (alAt z i x t)) ∧
    ∀ t, HasDerivAt (fun u => alLog p σ (alAt z i x u))
      (alScore p (i.val+1) σ x (alAt z i x t)) t

def ALLogDiffStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alPosition d L →
    alValueDiff p d L → alLogDiff p d L

def alFieldDiff (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (z : ALInput d L) i x σ j, j ≤ depth d →
    ContDiff ℝ 1 (fun t => alF p j σ x (alAt z i x t)) ∧
    ∀ t, HasDerivAt (fun u => alF p j σ x (alAt z i x u))
      (alFDer p j (i.val+1) σ x (alAt z i x t)) t

def ALFieldDiffStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alGradDiff p d L → alFieldDiff p d L

def ALProductDiffStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alLogDiff p d L → alFieldDiff p d L →
    ∀ j ≤ depth d, ∀ (i : Fin (depth d)) (σ : ALSpin d L) x,
      alSlice (alIndex i x) (alLog p σ) (alF p j σ x) (alMultiplier p j (i.val+1) σ x)

def ALScoreBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alRegular p d L →
    ∀ b (σ : ALSpin d L) x, alBounded (alScore p b σ x)

def ALFieldBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → alRegular p d L →
    ∀ j ≤ depth d, ∀ b (σ : ALSpin d L) x, alBounded (alF p j σ x) ∧ alBounded (alFDer p j b σ x)

def ALMultiplierBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) j b (σ : ALSpin d L) x,
    alBounded (alF p j σ x) → alBounded (alFDer p j b σ x) → alBounded (alScore p b σ x) →
    alBounded (alMultiplier p j b σ x)

def alVanish (f : ALInput d L → ℝ) : Prop :=
  Integrable f (iid (Inputs d L)).toMeasure ∧ (∫ z, f z ∂(iid (Inputs d L)).toMeasure) = 0

def alRealSlot (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ j ≤ depth d, ∀ (i : Fin (depth d)) (σ : ALSpin d L) x,
    alVanish (fun z => Real.exp (alLog p σ z) *
      (alF p j σ x z * z (alIndex i x) - alMultiplier p j (i.val+1) σ x z))

def ALRealSlotStatement : Prop :=
  ALMomentsStatement → ALSteinStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    pathFacts p d L → alRegular p d L → alRealSlot p d L

def alSlots (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ j ≤ depth d, ∀ b, 1 ≤ b → ∀ (σ : ALSpin d L) x, alVanish (alResidual p j b σ x)

def ALSlotsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alRealSlot p d L → alSlots p d L

end Parisi
