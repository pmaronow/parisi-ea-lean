module
public import Parisi.AuxPath.Statements.Walk

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial
namespace AuxPath
variable {d : Dim} {L : Side} {j : ℕ}

def baseLaw (d : Dim) (L : Side) (j : ℕ) : Measure (Hist d L j) :=
  Measure.pi fun _ : Fin j => (iid (Torus d L)).toMeasure

def logD (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (x : Vec d L) : Pay d L j :=
  fun w σ => endEnergy H (posAt s x w j) σ - m d j * backward H s j x -
    (∑ k ∈ Finset.range j, backward H s (j - (k+1)) (posAt s x w (k+1))) / levels d

def weight (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (x : Vec d L) (F : Pay d L j)
    (w : Hist d L j) : ℝ := ∑ σ, Real.exp (logD H s j x w σ) * F w σ

def flatMass (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (x : Vec d L) : Prop :=
  let f := weight H s j x (fun _ _ => 1)
  Integrable f (baseLaw d L j) ∧ (∫ w, f w ∂baseLaw d L j) = 1

def flatAt (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) : Prop :=
  ∀ x : Vec d L, flatMass H s j x ∧ ∀ (F : Pay d L j) (b : ℝ), allowed F b →
    Integrable (weight H s j x F) (baseLaw d L j) ∧
    (∫ w, weight H s j x F w ∂baseLaw d L j) = walk H s j x F

def testOK (F : Noise (Torus d L) → Pay d L (depth d)) (b : ℝ) : Prop :=
  0 ≤ b ∧ Measurable (fun w : Noise (Torus d L) × Spatial.Path d L × Cube d L =>
    F w.1 w.2.1 w.2.2) ∧ ∀ ω w σ, |F ω w σ| ≤ b

def averaged (p : Parameters) (s : ℝ) (F : Noise (Torus d L) → Pay d L (depth d)) : ℝ :=
  ∫ ω, walk (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω)
    ∂(iid (Features (Torus d L))).toMeasure

def coeff (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (x y : Vec d L) : ℝ :=
  Real.exp (m d (j+1) * (nextLog H s j x y - backward H s (j+1) x))

end AuxPath
open AuxPath

def auxPathConsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (j : ℕ),
    MeasurePreserving (fun p : Vec d L × Hist d L j => (Fin.cons p.1 p.2 : Hist d L (j+1)))
      ((iid (Torus d L)).toMeasure.prod (baseLaw d L j)) (baseLaw d L (j+1))

def auxPathSplitStatement : Prop :=
  ∀ (d : Dim) (L : Side), MeasurePreserving
    (fun z : Inputs d L → ℝ => (noisePart z, pathPart z)) (iid (Inputs d L)).toMeasure
    ((iid (Features (Torus d L))).toMeasure.prod (baseLaw d L (depth d)))

def auxPathDensityStepStatement : Prop :=
  auxPathPositionStatement →
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (x y : Vec d L)
    (w : Hist d L j) (σ : Cube d L),
    Real.exp (logD H s (j+1) x (Fin.cons y w) σ) =
      coeff H s j x y * Real.exp (logD H s j (advance s x y) w σ)

def auxPathDensityRootStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : ℝ) (z : Inputs d L → ℝ) (σ : Cube d L),
    logD (profileEnergy p (torusK d L) (noisePart z)) s (depth d) 0 (pathPart z) σ =
      pathLog p s z σ

def auxPathWeightMeasStatement : Prop :=
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (s : ℝ) (j : ℕ), j ≤ depth d →
    ∀ (A : Type) [MeasurableSpace A] (H : A → Cube d L → ℝ) (x : A → Vec d L)
      (F : A → Pay d L j), Measurable H → Measurable x →
      Measurable (fun q : A × Hist d L j × Cube d L => F q.1 q.2.1 q.2.2) →
      Measurable (fun q : A × Hist d L j => weight (H q.1) s j (x q.1) (F q.1) q.2)

def auxPathFlatZeroStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ), flatAt H s 0

def auxPathMassStepStatement : Prop :=
  auxPathConsStatement → auxPathPositionStatement → auxPathDensityStepStatement →
  auxPathWeightMeasStatement → auxPathNormalizeStatement → auxPathStepStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (s : ℝ) (j : ℕ),
    j < depth d → flatAt H s j → ∀ x, flatMass H s (j+1) x

def auxPathWeightIntStatement : Prop :=
  auxPathWeightMeasStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (s : ℝ) (j : ℕ),
    j ≤ depth d → ∀ x, flatMass H s j x → ∀ (F : Pay d L j) (b : ℝ), allowed F b →
      Integrable (weight H s j x F) (baseLaw d L j) ∧
      (∫ w, |weight H s j x F w| ∂baseLaw d L j) ≤ b

def auxPathFlatStepStatement : Prop :=
  auxPathConsStatement → auxPathPositionStatement → auxPathDensityStepStatement →
  auxPathWeightMeasStatement → auxPathWeightIntStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (s : ℝ) (j : ℕ),
    j < depth d → flatAt H s j → (∀ x, flatMass H s (j+1) x) → flatAt H s (j+1)

def auxPathFlatStatement : Prop :=
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (s : ℝ) (j : ℕ),
    j ≤ depth d → flatAt H s j

def auxPathAverageIntStatement : Prop :=
  auxPathFlatStatement → auxPathWeightMeasStatement → auxPathWeightIntStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), analytic d L → ∀ (s : ℝ)
    (F : Noise (Torus d L) → Pay d L (depth d)) (b : ℝ), testOK F b →
    Integrable (fun q : Noise (Torus d L) × Spatial.Path d L =>
      weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2)
      ((iid (Features (Torus d L))).toMeasure.prod (baseLaw d L (depth d)))

def auxPathAverageStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), analytic d L → ∀ s : ℝ,
    pathMean (d := d) (L := L) p s (fun _ _ => 1) = 1 ∧
    ∀ (F : Noise (Torus d L) → Pay d L (depth d)) (b : ℝ), testOK F b →
      Integrable (fun ω => walk (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω))
        (iid (Features (Torus d L))).toMeasure ∧
      pathMean p s (fun z => F (noisePart z) (pathPart z)) = averaged p s F

def auxPathAverageJoinStatement : Prop :=
  auxPathSplitStatement → auxPathDensityRootStatement → auxPathFlatStatement →
  auxPathWeightMeasStatement → auxPathWeightIntStatement → auxPathAverageIntStatement →
  auxPathAverageStatement

end Parisi
