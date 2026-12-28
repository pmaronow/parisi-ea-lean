module
public import Parisi.Spatial.Path
public import Parisi.Local.Interface
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ContDiff
namespace Parisi
open Spatial Local Contracts

variable {d : Dim} {L : Side}

def auxPathProjPreserves {I : Type} (A : (I → ℝ) → I → ℝ) : Prop :=
  MeasurableEmbedding A ∧ MeasurePreserving A (iid I).toMeasure (iid I).toMeasure

def auxPathProjGauge (σ : Spin (Torus d L)) (z : Inputs d L → ℝ) : Inputs d L → ℝ :=
  Sum.elim (gaugeNoise σ (noisePart z)) (fun ix => signedVec σ (pathPart z ix.1) ix.2)

def auxPathProjShift (a : Torus d L) (x : Vec d L) : Vec d L := fun y => x (y + a)

def auxPathProjAction (A : Vec d L → Vec d L) (g : Equiv.Perm (Spin (Torus d L)))
    (T : (Inputs d L → ℝ) → Inputs d L → ℝ) : Prop :=
  auxPathProjPreserves A ∧
  (∀ x y : Vec d L, ∀ c : ℝ, A (x + c • y) = A x + c • A y) ∧
  (∀ x τ, twist (fun _ => 1) (A x) (g τ) = twist (fun _ => 1) x τ) ∧
  (∀ (p : Parameters) z τ,
    profileEnergy p (torusK d L) (noisePart (T z)) (g τ) =
      profileEnergy p (torusK d L) (noisePart z) τ) ∧
  ∀ z k, pathAt (pathPart (T z)) k = A (pathAt (pathPart z) k)

def auxPathProjSignedStatement : Prop :=
  GaussianStatement → ∀ (I : Type) [Fintype I] (c : I → ℝ),
    (∀ i, c i ^ 2 = 1) → auxPathProjPreserves (fun z i => c i * z i)

def auxPathProjPermStatement : Prop :=
  ∀ (I : Type) [Fintype I] (π : Equiv.Perm I), auxPathProjPreserves (fun z => z ∘ π)

def auxPathProjGaugeLawStatement : Prop :=
  GaugeStatement → ∀ (d : Dim) (L : Side) (σ : Spin (Torus d L)),
    auxPathProjPreserves (fun (z : Fin (depth d) × Torus d L → ℝ) i =>
      sign (σ i.2) * z i) → auxPathProjPreserves (auxPathProjGauge σ)

def auxPathProjGaugeActionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (σ : Spin (Torus d L)), auxPathProjPreserves (signedVec σ) →
    ∃ g : Equiv.Perm (Spin (Torus d L)), g σ = allPlus _ ∧
      auxPathProjAction (signedVec σ) g (auxPathProjGauge σ)

def auxPathProjEdgesStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (a : Torus d L),
    ∃ π : Equiv.Perm (Features (Torus d L)), ∀ (p : Parameters) (noise : Noise (Torus d L)) τ,
      profileEnergy p (torusK d L) (noise ∘ π) (fun y => τ (y + a)) =
        profileEnergy p (torusK d L) noise τ

def auxPathProjShiftActionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Torus d L), auxPathProjPreserves (auxPathProjShift a) →
    ∀ π : Equiv.Perm (Features (Torus d L)),
    (∀ (p : Parameters) (noise : Noise (Torus d L)) τ,
      profileEnergy p (torusK d L) (noise ∘ π) (fun y => τ (y + a)) =
        profileEnergy p (torusK d L) noise τ) →
    ∃ (e : Equiv.Perm (Inputs d L)) (g : Equiv.Perm (Spin (Torus d L))),
      g (allPlus _) = allPlus _ ∧ auxPathProjAction (auxPathProjShift a) g (fun z => z ∘ e) ∧
      ∀ (z : Inputs d L → ℝ) i y, pathPart (z ∘ e) i y = pathPart z i (y + a)

def auxPathProjLogStatement : Prop :=
  ∀ (d : Dim) (L : Side) (A : Vec d L → Vec d L) (g : Equiv.Perm (Spin (Torus d L)))
    (T : (Inputs d L → ℝ) → Inputs d L → ℝ), auxPathProjAction A g T →
    ∀ (p : Parameters) z σ, pathLog p 1 (T z) (g σ) = pathLog p 1 z σ

def auxPathProjGauged (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ σ : Spin (Torus d L), auxPathProjPreserves (auxPathProjGauge σ) ∧
    ∀ z, pathLog p 1 (auxPathProjGauge σ z) (allPlus _) = pathLog p 1 z σ

def auxPathProjTranslated (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ a : Torus d L, ∃ T : (Inputs d L → ℝ) → Inputs d L → ℝ,
    auxPathProjPreserves T ∧
    (∀ z, pathLog p 1 (T z) (allPlus _) = pathLog p 1 z (allPlus _)) ∧
    ∀ z i y, pathPart (T z) i y = pathPart z i (y + a)

def auxPathProjWeight (p : Parameters) (z : Inputs d L → ℝ) : ℝ :=
  Fintype.card (Spin (Torus d L)) * Real.exp (pathLog p 1 z (allPlus _))

def auxPathProjNormalizeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxPathProjGauged p d L →
    ContDiff ℝ ∞ (potential p 1 (allPlus (Torus d L))) →
    (∀ σ : Spin (Torus d L),
      Integrable (fun z => Real.exp (pathLog p 1 z σ)) (iid (Inputs d L)).toMeasure) →
    pathMean (d := d) (L := L) p 1 (fun _ _ => 1) = 1 →
    Continuous (auxPathProjWeight (d := d) (L := L) p) ∧
    Integrable (auxPathProjWeight p) (iid (Inputs d L)).toMeasure ∧
    (∫ z, auxPathProjWeight p z ∂(iid (Inputs d L)).toMeasure) = 1

def auxPathProjWeighted (p : Parameters) (Q : Law (Inputs d L → ℝ)) : Prop :=
  ∀ F : (Inputs d L → ℝ) → ℝ, Integrable F Q.toMeasure →
    Integrable (fun z => auxPathProjWeight p z * F z) (iid (Inputs d L)).toMeasure ∧
    (∫ z, auxPathProjWeight p z * F z ∂(iid (Inputs d L)).toMeasure) =
      ∫ z, F z ∂Q.toMeasure

def auxPathProjTiltStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side),
    Continuous (auxPathProjWeight (d := d) (L := L) p) →
    Integrable (auxPathProjWeight p) (iid (Inputs d L)).toMeasure →
    (∫ z, auxPathProjWeight p z ∂(iid (Inputs d L)).toMeasure) = 1 →
    ∃ Q : Law (Inputs d L → ℝ),
      Q.toMeasure = (iid (Inputs d L)).toMeasure.withDensity
        (fun z => ENNReal.ofReal (auxPathProjWeight p z)) ∧ auxPathProjWeighted p Q

def auxPathProjProductStatement : Prop :=
  ∀ (I : Type) [Fintype I], (iid I).toMeasure =
    volume.withDensity (fun z : I → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i)))

def auxPathProjDensityStatement : Prop :=
  ∀ (I : Type) [Fintype I], (iid I).toMeasure =
    volume.withDensity (fun z : I → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) →
    ∃ C : ℝ, 0 < C ∧ (iid I).toMeasure =
      volume.withDensity (fun z : I → ℝ => ENNReal.ofReal (C * Real.exp (-(sqNorm z) / 2)))

def auxPathProjCurvatureStatement : Prop :=
  ∀ (I : Type) [Fintype I] (U : (I → ℝ) → ℝ), ContDiff ℝ ∞ U →
    (∀ z v : I → ℝ, (∑ i, v i ^ 2) ≤ deriv (deriv (fun t : ℝ => U (z + t • v))) 0) →
    ∀ z, curvature 1 U z

def auxPathProjVolumeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (Q : Law (Inputs d L → ℝ)),
    Continuous (auxPathProjWeight (d := d) (L := L) p) →
    Q.toMeasure = (iid (Inputs d L)).toMeasure.withDensity
      (fun z => ENNReal.ofReal (auxPathProjWeight p z)) →
    ∀ C : ℝ, 0 < C → (iid (Inputs d L)).toMeasure =
      volume.withDensity (fun z => ENNReal.ofReal (C * Real.exp (-(sqNorm z) / 2))) →
    densityOn Q Set.univ (potential p 1 (allPlus _))

def auxPathProjLinearStatement : Prop :=
  BrascampStatement → ∀ (I : Type) [Fintype I] [DecidableEq I] (Q : Law (I → ℝ)),
    strongLaw 1 Q →
    (∀ i, Integrable (fun z => z i) Q.toMeasure) ∧
    ∀ b : I → ℝ, Integrable (fun z => (lin b z) ^ 2) Q.toMeasure ∧
      varOf Q (lin b) ≤ sqNorm b

def auxPathProjMeanStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (Q : Law (Inputs d L → ℝ)),
    auxPathProjWeighted p Q → auxPathProjTranslated p d L →
    (∀ i, Integrable (fun z => z i) Q.toMeasure) →
    ∀ i y y', (∫ z, pathPart z i y ∂Q.toMeasure) = ∫ z, pathPart z i y' ∂Q.toMeasure

def auxPathProjCenterStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Q : Law (Inputs d L → ℝ)), SpectrumFacts d L →
    (∀ i, Integrable (fun z => z i) Q.toMeasure) →
    (∀ i y y', (∫ z, pathPart z i y ∂Q.toMeasure) = ∫ z, pathPart z i y' ∂Q.toMeasure) →
    ∀ k x, (∫ z, projectedDifference k z (allPlus _) x ∂Q.toMeasure) = 0

def auxPathProjCoeff (k : ℕ) (x : Torus d L) : Inputs d L → ℝ :=
  Sum.elim (fun _ => 0) (fun iy => centered d L x iy.2 *
    ((if iy.1.val + 1 = k then 1 else 0) - (if iy.1.val + 1 = k+1 then 1 else 0)))

def auxPathProjExpandStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (x : Torus d L),
    (fun z => projectedDifference k z (allPlus _) x) = lin (auxPathProjCoeff k x)

def auxPathProjBlocksStatement : Prop :=
  ∀ (d : Dim) (L : Side), ∀ k ∈ Finset.Icc 1 (depth d), ∀ x : Torus d L,
    sqNorm (auxPathProjCoeff k x) =
      (if k < depth d then 2 else 1) * sizeSq (centered d L x)

def auxPathProjRowStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L → ∀ (k : ℕ) (x : Torus d L),
    (if k < depth d then 2 else 1) * sizeSq (centered d L x) ≤ 2 * rho d L

def auxPathProjSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Q : Law (Inputs d L → ℝ)) (k : ℕ),
    (∀ x, (∫ z, projectedDifference k z (allPlus _) x ∂Q.toMeasure) = 0) →
    (∀ x, Integrable (fun z => (projectedDifference k z (allPlus _) x) ^ 2) Q.toMeasure ∧
      varOf Q (fun z => projectedDifference k z (allPlus _) x) ≤ 2 * rho d L) →
    Integrable (fun z => sizeSq (projectedDifference k z (allPlus _))) Q.toMeasure ∧
    (∫ z, sizeSq (projectedDifference k z (allPlus _)) ∂Q.toMeasure) ≤
      2 * Fintype.card (Torus d L) * rho d L

def auxPathProjReturnStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (Q : Law (Inputs d L → ℝ)),
    auxPathProjGauged p d L → auxPathProjWeighted p Q → ∀ k : ℕ,
    Integrable (fun z => sizeSq (projectedDifference k z (allPlus _))) Q.toMeasure →
    pathMean p 1 (fun (z : Inputs d L → ℝ) σ => sizeSq (projectedDifference k z σ)) =
      ∫ z, sizeSq (projectedDifference k z (allPlus _)) ∂Q.toMeasure

def auxPathProjConclusionStatement : Prop :=
  GaussianStatement → GaugeStatement → BrascampStatement → GeometryStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), SpectrumFacts d L →
    (∀ σ : Spin (Torus d L),
      ContDiff ℝ ∞ (potential p 1 σ) ∧
      (∀ z v : Inputs d L → ℝ, (∑ i, v i ^ 2) ≤
        deriv (deriv (fun t : ℝ => potential p 1 σ (z + t • v))) 0) ∧
      Integrable (fun z => Real.exp (pathLog p 1 z σ)) (iid (Inputs d L)).toMeasure) →
    pathMean (d := d) (L := L) p 1 (fun _ _ => 1) = 1 →
    ∀ k ∈ Finset.Icc 1 (depth d),
      pathMean p 1 (fun (z : Inputs d L → ℝ) σ => sizeSq (projectedDifference k z σ))
        ≤ 2 * Fintype.card (Torus d L) * rho d L

end Parisi
