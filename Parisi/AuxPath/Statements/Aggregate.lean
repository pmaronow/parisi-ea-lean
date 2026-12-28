module
public import Parisi.AuxPath.Statements.Tower
public import Parisi.AuxPath.Statements.Response

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial
namespace AuxPath
variable {d : Dim} {L : Side}

abbrev Obs (d : Dim) (L : Side) := (Inputs d L → ℝ) → Cube d L → ℝ

def boundedObs (f : Obs d L) : Prop :=
  (∀ σ, Measurable (fun z => f z σ)) ∧ ∃ C, ∀ z σ, |f z σ| ≤ C

def realNoise (d : Dim) (L : Side) := (iid (Features (Torus d L))).toMeasure

def inserted (p : Parameters) (x y : Torus d L) (k : ℕ) : Obs d L :=
  fun z σ => levelSpinPair p z k x y * pair x y σ

def changeSq (p : Parameters) (x : Torus d L) (k : ℕ) : Obs d L :=
  fun z _ => (levelGradient p z (k+1) x - levelGradient p z k x)^2

def jumpAverage (p : Parameters) (x : Torus d L) (k : ℕ) : Prop :=
  let f := fun ω => jumpSq (profileEnergy p (torusK d L) ω) (site x) k
  boundedObs (changeSq p x k) ∧ Integrable f (realNoise d L) ∧
    pathMean p 1 (changeSq p x k) = ∫ ω, f ω ∂realNoise d L

def pairAverage (p : Parameters) (x y : Torus d L) (k : ℕ) : Prop :=
  let f := fun ω => insertion (profileEnergy p (torusK d L) ω) (pair x y) k
  boundedObs (inserted p x y k) ∧ Integrable f (realNoise d L) ∧
    pathMean p 1 (inserted p x y k) = ∫ ω, f ω ∂realNoise d L

def avgJumpBound (p : Parameters) (d : Dim) (L : Side) : Prop :=
  (∑ k ∈ Finset.range (depth d), pathMean p 1 (fun (z : Inputs d L → ℝ) _ =>
    sizeSq (levelGradient p z (k+1) - levelGradient p z k))) ≤ Fintype.card (Torus d L)

def avgPairEq (p : Parameters) (x y : Torus d L) : Prop :=
  expect p .auxiliary ∅ (fun σ => u σ 0 1 x * u σ 0 1 y) =
    (∑ k ∈ Finset.range (levels d), pathMean p 1 (inserted p x y k)) / levels d

def traceEq (p : Parameters) (d : Dim) (L : Side) : Prop :=
  expect p .auxiliary ∅ (fun (σ : Config d L) => sizeSq (act (centered d L) (u σ 0 1))) =
    (∑ k ∈ Finset.range (levels d), pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
      sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k))) / levels d

def expInt (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ σ : Cube d L, Integrable (fun z => Real.exp (pathLog p 1 z σ)) (iid (Inputs d L)).toMeasure

def linearMean (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ) (F : I → Obs d L), (∀ i, boundedObs (F i)) →
    pathMean p 1 (fun z σ => ∑ i, a i * F i z σ) = ∑ i, a i * pathMean p 1 (F i)

end AuxPath
open AuxPath

def auxPathMeanSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), expInt p d L → linearMean p d L

def auxPathPrefixJointStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), controls d L →
  ∀ (B : Cube d L → ℝ), (∀ σ, |B σ| ≤ 1) → ∀ k ≤ depth d,
    let f := fun (ω : Noise (Torus d L)) (w : Spatial.Path d L) =>
      prefixMean (profileEnergy p (torusK d L) ω) B k w
    Measurable (Function.uncurry f) ∧ ∀ ω w, |f ω w| ≤ 1

def auxPathJumpAverageStatement : Prop :=
  auxPathAverageStatement → auxPathPrefixJointStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), analytic d L → controls d L → levelIDs p d L →
    ∀ (x : Torus d L) (k : ℕ), k < depth d → jumpAverage p x k

def auxPathPairAverageStatement : Prop :=
  auxPathAverageStatement → auxPathPrefixJointStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), analytic d L → controls d L → levelIDs p d L →
    ∀ (x y : Torus d L) (k : ℕ), k ≤ depth d → pairAverage p x y k

def auxPathJumpIntegrateStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (x : Torus d L),
    (∀ k < depth d, jumpAverage p x k) →
    (∀ H : Cube d L → ℝ, (∑ k ∈ Finset.range (depth d), jumpSq H (site x) k) ≤ 1) →
    (∑ k ∈ Finset.range (depth d), pathMean p 1 (changeSq p x k)) ≤ 1

def auxPathJumpTotalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), linearMean p d L →
    (∀ (x : Torus d L) (k : ℕ), k < depth d → jumpAverage p x k) →
    (∀ x : Torus d L, (∑ k ∈ Finset.range (depth d), pathMean p 1 (changeSq p x k)) ≤ 1) →
    avgJumpBound p d L

def auxPathPairIntegrateStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (x y : Torus d L),
    (∀ k ≤ depth d, pairAverage p x y k) →
    (∀ H : Cube d L → ℝ, pairIdentity H (pair x y)) →
    expect p .auxiliary ∅ (fun σ => u σ 0 1 x * u σ 0 1 y) =
      (∫ ω, 1 - dTwo (profileEnergy p (torusK d L) ω) (pair x y) (depth d) 0
        ∂realNoise d L) → avgPairEq p x y

def auxPathProjectorFormStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L → ∀ v : Vec d L,
    sizeSq (act (centered d L) v) = ∑ x, ∑ y, centered d L x y * (v x * v y)

def auxPathSpinTraceStatement : Prop :=
  auxPathProjectorFormStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), SpectrumFacts d L →
    ∀ (k : ℕ) (z : Inputs d L → ℝ) (σ : Cube d L),
      sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k) =
        ∑ x, ∑ y, centered d L x y * inserted p x y k z σ

def auxPathTraceMeanStatement : Prop :=
  auxPathProjectorFormStatement → auxPathSpinTraceStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), SpectrumFacts d L → linearMean p d L →
    ∀ k ≤ depth d, (∀ x y : Torus d L, pairAverage p x y k) →
      pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
        sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k)) =
        ∑ x, ∑ y, centered d L x y * pathMean p 1 (inserted p x y k)

def auxPathReplicaIntStatement : Prop :=
  Contracts.AuxKernelStatement → Contracts.ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (x y : Torus d L),
    let G := fun e => (auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e
    (∀ e, Integrable (fun σ => u σ 0 1 x * u σ 0 1 y) (replicas (G e)).toMeasure) ∧
      Integrable (fun e => ∫ σ, u σ 0 1 x * u σ 0 1 y ∂(replicas (G e)).toMeasure) (ambient d L)

def auxPathReplicaSumStatement : Prop :=
  auxPathReplicaIntStatement → auxPathProjectorFormStatement →
  Contracts.AuxKernelStatement → Contracts.ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), SpectrumFacts d L →
    expect p .auxiliary ∅ (fun (σ : Config d L) => sizeSq (act (centered d L) (u σ 0 1))) =
      ∑ x, ∑ y, centered d L x y * expect p .auxiliary ∅ (fun σ => u σ 0 1 x * u σ 0 1 y)

def auxPathCollectStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side),
    (∀ x y : Torus d L, avgPairEq p x y) →
    (expect p .auxiliary ∅ (fun (σ : Config d L) => sizeSq (act (centered d L) (u σ 0 1))) =
      ∑ x, ∑ y, centered d L x y * expect p .auxiliary ∅ (fun σ => u σ 0 1 x * u σ 0 1 y)) →
    (∀ k ≤ depth d, pathMean p 1 (fun (z : Inputs d L → ℝ) σ =>
        sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k)) =
        ∑ x, ∑ y, centered d L x y * pathMean p 1 (inserted p x y k)) →
    traceEq p d L

def auxPathAggregateStatement : Prop :=
  auxPathAverageStatement → auxPathTowerStatement → auxPathResponseStatement →
  Contracts.AuxKernelStatement → Contracts.ReplicasStatement → auxPathIPLogStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), analytic d L → scalarFacts d L → SpectrumFacts d L →
    levelIDs p d L → expInt p d L → avgJumpBound p d L ∧ traceEq p d L

end Parisi
