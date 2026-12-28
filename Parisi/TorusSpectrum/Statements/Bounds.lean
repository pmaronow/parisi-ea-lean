module
public import Parisi.TorusSpectrum.Statements.Symbols
public import Parisi.TorusSpectrum.Statements.Rank

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def TSCompositionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M B : Mat d L) (v : Vec d L), act (mul M B) v = act M (act B v)

def TSMatrixExtStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M B : Mat d L), (∀ v, act M v = act B v) → M = B

def TSModeEnergyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v w : Vec d L) (a : ℝ),
    (∀ k, ‖ft w k‖ ≤ a * ‖ft v k‖) →
    ∑ k, ‖ft w k‖ ^ 2 ≤ a ^ 2 * ∑ k, ‖ft v k‖ ^ 2

def TSMeanEnergyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v w : Vec d L) (a : ℝ),
    mean (fun x => w x ^ 2) ≤ a ^ 2 * mean (fun x => v x ^ 2) →
    sizeSq w ≤ a ^ 2 * sizeSq v

def TSModeBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M : Mat d L) (a : ℝ), 0 ≤ a →
    (∀ v k, ‖ft (act M v) k‖ ≤ a * ‖ft v k‖) → OpBound M a

def TSMaskProjectionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M : Mat d L) (A : Finset (Torus d L)),
    TSSpatial M → TSMask M A → IsProjection M

def TSWalkBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side), OpBound (torusK d L) 1

def TSLowBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side), 0 ≤ eta d → OpBound (mul (torusK d L) (low d L)) (eta d)

def TSProjectionRowsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (P : Mat d L) (r : ℝ), IsProjection P →
    (∀ x, P x x = r) → RowBound P (Real.sqrt r)

def TSFixedStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    1 / (2 * (d.val : ℝ)) ≤ eta d → eta d < 1 / 2 → SpectrumFacts d L

end Parisi
