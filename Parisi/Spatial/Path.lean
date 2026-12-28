module
public import Parisi.Spatial.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi.Spatial

variable {d : Dim} {L : Side}

abbrev Inputs (d : Dim) (L : Side) :=
  Features (Torus d L) ⊕ (Fin (depth d) × Torus d L)

def noisePart (z : Inputs d L → ℝ) : Noise (Torus d L) := fun i => z (.inl i)

def pathPart (z : Inputs d L → ℝ) : Path d L := fun i x => z (.inr (i,x))

def backward (H : Spin (Torus d L) → ℝ) (s : ℝ) : ℕ → Vec d L → ℝ
  | 0, x => Real.log (partition (fun σ => H σ + twist (fun _ => 1) x σ))
  | j+1, x =>
    let m := ((levels d : ℝ) - (j+1 : ℕ)) / levels d
    Real.log (∫ y, Real.exp (m * backward H s j
      (fun a => x a + s * Real.sqrt (delta d) * y a)) ∂(iid (Torus d L)).toMeasure) / m

def levelFun (p : Parameters) (z : Inputs d L → ℝ) (s : ℝ) (k : ℕ) : Vec d L → ℝ :=
  backward (profileEnergy p (torusK d L) (noisePart z)) s (depth d - k)

def pathLog (p : Parameters) (s : ℝ) (z : Inputs d L → ℝ) (σ : Spin (Torus d L)) : ℝ :=
  let x := pathAt (pathPart z)
  profileEnergy p (torusK d L) (noisePart z) σ + twist (fun _ => s) (x (depth d)) σ -
    (∑ k ∈ Finset.range (levels d), levelFun p z s k (fun a => s * x k a)) / levels d

def potential (p : Parameters) (s : ℝ) (σ : Spin (Torus d L)) (z : Inputs d L → ℝ) : ℝ :=
  (∑ i, z i ^ 2) / 2 - pathLog p s z σ

def pathMean (p : Parameters) (s : ℝ)
    (F : (Inputs d L → ℝ) → Spin (Torus d L) → ℝ) : ℝ :=
  ∫ z, ∑ σ, Real.exp (pathLog p s z σ) * F z σ ∂(iid (Inputs d L)).toMeasure

def leafExponent (p : Parameters) (s : ℝ) (env : Env d L) (α : Leaves d)
    (σ : Spin (Torus d L)) : ℝ :=
  profileEnergy p (torusK d L) env.1 σ + twist (fun _ => s) (leafField env.2 α) σ

def leafMean (p : Parameters) (s : ℝ)
    (F : Noise (Torus d L) → Path d L → Spin (Torus d L) → ℝ) : ℝ :=
  ∫ env, (∫ α, ∑ σ, Real.exp (leafExponent p s env α σ) *
      F env.1 (Cascade.pathMarks α env.2.2) σ ∂env.2.1.toMeasure) /
    (∫ α, partition (leafExponent p s env α) ∂env.2.1.toMeasure) ∂ambient d L

def levelGradient (p : Parameters) (z : Inputs d L → ℝ) (k : ℕ) : Vec d L :=
  fun x => fderiv ℝ (levelFun p z 1 k) (pathAt (pathPart z) k) (Pi.single x 1)

def levelHessian (p : Parameters) (z : Inputs d L → ℝ) (k : ℕ) : Mat d L :=
  fun x y => fderiv ℝ (fderiv ℝ (levelFun p z 1 k))
    (pathAt (pathPart z) k) (Pi.single y 1) (Pi.single x 1)

def levelSpinPair (p : Parameters) (z : Inputs d L → ℝ) (k : ℕ) : Mat d L :=
  fun x y => deriv (fun h => backward (fun σ =>
    profileEnergy p (torusK d L) (noisePart z) σ + h * sign (σ x) * sign (σ y))
      1 (depth d - k) (pathAt (pathPart z) k)) 0

def levelCov (p : Parameters) (z : Inputs d L → ℝ) (k : ℕ) : Mat d L :=
  fun x y => levelSpinPair p z k x y - levelGradient p z k x * levelGradient p z k y

def increment (z : Path d L) (k : ℕ) : Vec d L :=
  fun x => ∑ i, if i.val + 1 = k then z i x else 0

def signedVec (σ : Spin (Torus d L)) (v : Vec d L) : Vec d L := fun x => sign (σ x) * v x

def psiLevel (p : Parameters) (k : ℕ) (z : Inputs d L → ℝ)
    (σ : Spin (Torus d L)) : Vec d L :=
  act (centered d L) (signedVec σ (levelGradient p z k))

def projectedTrace (σ : Spin (Torus d L)) (M : Mat d L) : ℝ :=
  ∑ x, ∑ y, centered d L x y * sign (σ y) * M y x * sign (σ x)

def projectedDifference (k : ℕ) (z : Inputs d L → ℝ) (σ : Spin (Torus d L)) : Vec d L :=
  act (centered d L) (signedVec σ
    (increment (pathPart z) k - increment (pathPart z) (k+1)))

def pathFacts (p : Parameters) (d : Dim) (L : Side) : Prop :=
  (∀ s ∈ Icc (0:ℝ) 1,
    (∀ F : Noise (Torus d L) → Path d L → Spin (Torus d L) → ℝ,
      Measurable (fun w : Noise (Torus d L) × Path d L × Spin (Torus d L) =>
        F w.1 w.2.1 w.2.2) → (∀ env z σ, |F env z σ| ≤ 1) →
      leafMean p s F = pathMean p s (fun z => F (noisePart z) (pathPart z))) ∧
    ∀ σ : Spin (Torus d L),
      ContDiff ℝ ∞ (potential p s σ) ∧
      (∀ z v : Inputs d L → ℝ, (∑ i, v i ^ 2) ≤
        deriv (deriv (fun t : ℝ => potential p s σ (z + t • v))) 0) ∧
      Integrable (fun z => Real.exp (pathLog p s z σ)) (iid (Inputs d L)).toMeasure) ∧
  (∀ k ≤ depth d, ∀ z : Inputs d L → ℝ,
    ContDiff ℝ ∞ (levelFun p z 1 k) ∧
    (∀ x, |levelGradient p z k x| ≤ 1) ∧
    (∀ v : Vec d L, 0 ≤ ip v (act (levelCov p z k) v) ∧
      ((k : ℝ) + 1) / levels d * ip v (act (levelCov p z k) v)
        ≤ ip v (act (levelHessian p z k) v))) ∧
  (∑ k ∈ Finset.range (depth d), pathMean p 1 (fun (z : Inputs d L → ℝ) _ =>
    sizeSq (levelGradient p z (k+1) - levelGradient p z k))) ≤ Fintype.card (Torus d L) ∧
  (∀ k ∈ Finset.Icc 1 (depth d),
    pathMean p 1 (fun (z : Inputs d L → ℝ) σ => sizeSq (projectedDifference k z σ))
      ≤ 2 * Fintype.card (Torus d L) * rho d L) ∧
  (∀ k ≤ depth d, ∀ z : Inputs d L → ℝ, ∀ σ,
     projectedTrace σ (levelCov p z k) ≤ Fintype.card (Torus d L)) ∧
  expect p .auxiliary ∅ (fun (σ : Config d L) => sizeSq (act (centered d L) (u σ 0 1))) =
    (∑ k ∈ Finset.range (levels d), pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
      sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k))) / levels d

def isolatedLevel (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k ∈ Finset.Icc 1 (depth d), ∀ j : ℕ, j+1 = k ∨ j = k →
    (if j = k then pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
        projectedTrace σ (levelHessian p z k)) else 0) =
      pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
        ip (psiLevel p j z σ) (psiLevel p k z σ)) / levels d +
      pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
        ip (psiLevel p j z σ) (projectedDifference k z σ)) / Real.sqrt (delta d)

end Parisi.Spatial
