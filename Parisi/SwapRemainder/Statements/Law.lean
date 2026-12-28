module
public import Parisi.SwapRemainder.Statements.Base

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side} {n : ℕ}

def sRFiber (z : SRTuple d L n) : Set (Config d L) :=
  {σ | (fun j : Fin n => σ j.val) = z}

def sRAtom (z : SRTuple d L n) : Test d L := (sRFiber z).indicator (fun _ => 1)

def SRFiberStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (z : SRTuple d L n),
    MeasurableSet (sRFiber z) ∧ First n (sRAtom z) ∧
    (∀ σ, 0 ≤ sRAtom z σ ∧ sRAtom z σ ≤ 1) ∧
    ∀ w : SRTuple d L n, sRAtom z (sRFill w) = if w = z then 1 else 0

def SRInnerStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (P : Law (Config d L)),
    (∀ z : SRTuple d L n, MeasurableSet (sRFiber z)) →
    ∀ U : Test d L, First n U → Integrable U P.toMeasure ∧
    (∫ σ, U σ ∂P.toMeasure) = ∑ z : SRTuple d L n, P.toMeasure.real (sRFiber z) * U (sRFill z)

def SRKernelAtomStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Dim) (L : Side) (P : Ω → Law (Config d L)), Measurable P →
    ∀ A : Set (Config d L), MeasurableSet A →
      let w := fun ω => (P ω).toMeasure.real A
      Measurable w ∧ Integrable w μ ∧ (∀ ω, 0 ≤ w ω)

def SRMixStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Dim) (L : Side) (P : Ω → Law (Config d L)),
    (∀ (n : ℕ) (z : SRTuple d L n),
      Integrable (fun ω => (P ω).toMeasure.real (sRFiber z)) μ) →
    (∀ (n : ℕ) (ω : Ω) (U : Test d L), First n U →
      (∫ σ, U σ ∂(P ω).toMeasure) =
        ∑ z : SRTuple d L n, (P ω).toMeasure.real (sRFiber z) * U (sRFill z)) →
    (∀ (n : ℕ) (U : Test d L), First n U →
      Integrable (fun ω => ∫ σ, U σ ∂(P ω).toMeasure) μ) ∧
    sRFinite (fun U : Test d L => ∫ ω, ∫ σ, U σ ∂(P ω).toMeasure ∂μ)

def SRFixedPairStatement : Prop :=
  ReplicasStatement → ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))),
    sRPair (fun U : Test d L => ∫ σ, U σ ∂(replicas G).toMeasure)

def SRMarkedStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), auxFacts p d L →
    ∀ K : Mat d L,
      let E := fun U : Test d L => markedAverage p K (amp d L i ∅) ∅ (fun _ => U)
      sRFinite E ∧ sRPair E

def SRLawStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    auxFacts p d L → sRPathLaw p d L i

end Parisi
