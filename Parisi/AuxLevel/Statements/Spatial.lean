module
public import Parisi.AuxLevel.Statements.Targets

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def alShift (x : Torus d L) (v : Vec d L) : Vec d L := fun y => v (y+x)

def alHigh (s : Torus d L) (v : Vec d L) : Vec d L :=
  act (high d L) (diff s (act (torusK d L) v))

def alPair (q : ALSpin d L × ALSpin d L) : Vec d L :=
  fun x => sign (q.1 x) * sign (q.2 x)

def alPairWeight (G : Law (ALSpin d L)) (q : ALSpin d L × ALSpin d L) : ℝ :=
  G.toMeasure.real {q.1} * G.toMeasure.real {q.2}

def alShiftRule (d : Dim) (L : Side) : Prop :=
  ∀ M : Mat d L,
    (∀ x y z, M (x+z) (y+z) = M x y) →
    ∀ x v, act M (alShift x v) = alShift x (act M v)

def ALShiftActionStatement : Prop := ∀ d L, alShiftRule d L

def ALHighMoveStatement : Prop :=
  ∀ (d : Dim) (L : Side), alShiftRule d L → SpectrumFacts d L → alTranslation d L →
    ∀ (σ : Config d L) x, gradHi d L (move σ x) 0 = gradHi d L σ x

def ALCenterMoveStatement : Prop :=
  ∀ (d : Dim) (L : Side), alShiftRule d L → SpectrumFacts d L →
    ∀ s (v : Vec d L), alHigh s v = diff s (act (torusK d L) (act (centered d L) v))

def ALDiffBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side), OpBound (torusK d L) 1 →
    ∀ s (v : Vec d L), sizeSq (diff s (act (torusK d L) v)) ≤ 4 * sizeSq v

def ALHighBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L → ∀ s (v : Vec d L),
    sizeSq (alHigh s v) ≤ 4 * sizeSq (act (centered d L) v)

def alEval (G : Law (ALSpin d L)) : Prop :=
  ∀ f : ALSpin d L × ALSpin d L → ℝ,
    Integrable (fun σ : Config d L => f (σ 0, σ 1)) (replicas G).toMeasure ∧
    (∫ σ : Config d L, f (σ 0, σ 1) ∂(replicas G).toMeasure) =
      ∑ q, alPairWeight G q * f q

def ALPairEvalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (ALSpin d L)), alEval G

def alWeights (G : Env d L → Law (ALSpin d L)) : Prop :=
    ∀ q, Integrable (fun ω => alPairWeight (G ω) q) (ambient d L) ∧
      0 ≤ ∫ ω, alPairWeight (G ω) q ∂ambient d L

def ALPairWeightsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Env d L → Law (ALSpin d L)), Measurable G → alWeights G

def alUnpinned (p : Parameters) (d : Dim) (L : Side) :=
  (auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅

def alMixture (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∃ w : ALSpin d L × ALSpin d L → ℝ, (∀ q, 0 ≤ w q) ∧
    ∀ f : ALSpin d L × ALSpin d L → ℝ,
      expect p .auxiliary ∅ (fun σ => f (σ 0, σ 1)) = ∑ q, w q * f q

def ALMixtureStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side),
    (∀ ω, alEval (alUnpinned p d L ω)) → alWeights (alUnpinned p d L) → alMixture p d L

def ALSiteMomentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → alTranslation d L →
    (∀ (σ : Config d L) x, gradHi d L (move σ x) 0 = gradHi d L σ x) → ∀ x : Torus d L,
    expect p .auxiliary ∅ (fun σ => gradHi d L σ x ^ 2) = g p d L .auxiliary

def ALSpaceSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alMixture p d L →
    (∀ x : Torus d L, expect p .auxiliary ∅ (fun σ => gradHi d L σ x ^ 2) =
      g p d L .auxiliary) →
    expect p .auxiliary ∅ (fun σ => sizeSq (gradHi d L σ)) = alN d L * g p d L .auxiliary

def ALSpaceOrderStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alMixture p d L →
    (∀ v : Vec d L, sizeSq (alHigh (unit d L) v) ≤ 4 * sizeSq (act (centered d L) v)) →
    expect p .auxiliary ∅ (fun σ => sizeSq (gradHi d L σ)) ≤ 4 * alMass p d L

end Parisi
