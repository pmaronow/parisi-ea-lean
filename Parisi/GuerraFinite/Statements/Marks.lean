module
public import Parisi.GuerraFinite.Statements.Images
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Cascade Contracts

variable {r : ℕ} {V : Type}

def gfRoll : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, _, f => f
  | n+1, m, v, f => smooth (m 0) (v 0) (gfRoll n (Fin.tail m) (Fin.tail v) f)

def gfShift (s : ℝ) (b z : V → ℝ) (i : V) : ℝ := b i + Real.sqrt s * z i

def gfPay [Fintype V] (v : Fin r → ℝ) (f : ℝ → ℝ) (x : V → ℝ)
    (y : Fin r → V → ℝ) : ℝ := ∑ i, f (x i + gfWalk v y i)

def gfSiteSum [Fintype V] (f : ℝ → ℝ) (x : V → ℝ) : ℝ := ∑ i, f (x i)

def gfMarkLog (X : (Fin r → V → ℝ) → ℝ)
    (wz : Law (Branches r) × GFMarks V r) : ℝ := Real.log (markedSum X wz.1 wz.2)

def GFTerminalLipStatement : Prop := LipschitzWith 1 terminal

def GFPayEnvelopeStatement : Prop :=
  GaussianStatement → ∀ (V : Type) [Fintype V] (r : ℕ) (v : Fin r → ℝ)
    (f : ℝ → ℝ) (x : V → ℝ), LipschitzWith 1 f →
    MarkEnvelope (fun _ : Fin r => iid V) (gfPay v f x)

def GFSiteStepStatement : Prop :=
  ScalarSmoothingStatement →
  ∀ (V : Type) [Fintype V] (θ s : ℝ) (f : ℝ → ℝ) (x : V → ℝ),
    θ ∈ Ioo (0 : ℝ) 1 → 0 ≤ s → LipschitzWith 1 f →
    Real.log (∫ z, Real.exp (θ * gfSiteSum f (gfShift s x z)) ∂(iid V).toMeasure) / θ =
      gfSiteSum (smooth θ s f) x

def GFPayConsStatement : Prop :=
  ∀ (V : Type) [Fintype V] (r : ℕ) (v : Fin (r+1) → ℝ) (f : ℝ → ℝ)
    (x y : V → ℝ) (z : Fin r → V → ℝ),
      gfPay v f x (Fin.cons y z) = gfPay (Fin.tail v) f (gfShift (v 0) x y) z

def GFRollLipStatement : Prop :=
  ScalarSmoothingStatement →
  ∀ (r : ℕ) (m v : Fin r → ℝ) (f : ℝ → ℝ),
    ValidLevels m → (∀ j, 0 ≤ v j) → LipschitzWith 1 f →
      LipschitzWith 1 (gfRoll r m v f)

def GFSiteRecStatement : Prop :=
  ScalarSmoothingStatement → ∀ (V : Type) [Fintype V] (r : ℕ)
    (m v : Fin r → ℝ) (f : ℝ → ℝ),
    ValidLevels m → (∀ j, 0 ≤ v j) → LipschitzWith 1 f →
    ∀ x : V → ℝ,
      markRec r m (fun _ => iid V) (gfPay v f x) = gfSiteSum (gfRoll r m v f) x

def GFMarkValueStatement : Prop :=
  GaussianStatement → ScalarSmoothingStatement → CascadeMarkingStatement →
  ∀ (V : Type) [Fintype V] (r : ℕ) (m v : Fin r → ℝ) (f : ℝ → ℝ),
    ValidLevels m → (∀ j, 0 ≤ v j) → LipschitzWith 1 f →
    ∀ x : V → ℝ,
      let X := gfPay v f x
      let P := markedLaw m (fun _ => iid V)
      (∀ᵐ wz ∂P, Integrable (fun α => Real.exp (X (pathMarks α wz.2))) wz.1.toMeasure ∧
        0 < markedSum X wz.1 wz.2) ∧
      Integrable (gfMarkLog X) P ∧
      (∫ wz, gfMarkLog X wz ∂P) = gfSiteSum (gfRoll r m v f) x

def GFRootMeanStatement : Prop :=
  ScalarSmoothingStatement → ∀ (V : Type) [Fintype V] (s : ℝ) (f : ℝ → ℝ) (x : V → ℝ),
    0 ≤ s → LipschitzWith 1 f →
    Integrable (fun z => gfSiteSum f (gfShift s x z)) (iid V).toMeasure ∧
    (∫ z, gfSiteSum f (gfShift s x z) ∂(iid V).toMeasure) = gfSiteSum (smooth 0 s f) x

end Parisi
