module

public import Parisi.Concavity.Statements.Model

@[expose] public section
noncomputable section
namespace Parisi
open Local Set

def ccDirection {V : Type} (s w : Edge V → ℝ) : Noise V :=
  Sum.elim (fun _ => 0) (fun e => w e - s e)

def CcConcaveStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ), (∀ i, 0 ≤ h i) →
    ConcaveOn ℝ {s : Edge V → ℝ | ∀ e, 0 ≤ s e} (free h)

def CcConcaveAdapterStatement : Prop :=
  CcPressureStatement → CcConcaveStatement

def CcContinuousStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ), (∀ i, 0 ≤ h i) →
    ∀ e, ContinuousOn (fun s => edgeMoment h s e) {s | ∀ b, 0 ≤ s b}

def CcContinuousAdapterStatement : Prop :=
  CcSlopeStatement → CcContinuousStatement

def CcPathStatement : Prop :=
  ∀ (V : Type) (h : V → ℝ) (s w : Edge V → ℝ),
    (∀ u : ℝ, SpinGlass.affineVariances (Sum.elim h s) (ccDirection s w) u =
      Sum.elim h (fun e => (1-u)*s e + u*w e)) ∧
    ((∀ i, 0 ≤ h i) → (∀ e, 0 ≤ s e) → (∀ e, 0 ≤ w e) →
      ∀ u ∈ Icc (0 : ℝ) 1,
        SpinGlass.affineVariances (Sum.elim h s) (ccDirection s w) u ∈
          SpinGlass.varianceDomain (Features V))

def CcRateStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s w : Edge V → ℝ) (u : ℝ),
    (∑ i, ccDirection s w i * SpinGlass.monomialVarianceSlope (ccSites V)
      (SpinGlass.affineVariances (Sum.elim h s) (ccDirection s w) u) i) =
    varianceRate h s w u

def CcRateAdapterStatement : Prop :=
  CcPathStatement → CcSlopeStatement → CcRateStatement

def CcAffineAdapterStatement : Prop :=
  CcPressureStatement → CcPathStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s w : Edge V → ℝ),
    (∀ i, 0 ≤ h i) → (∀ e, 0 ≤ s e) → (∀ e, 0 ≤ w e) →
    ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => free h (fun e => (1-r)*s e + r*w e))
        (∑ i, ccDirection s w i * SpinGlass.monomialVarianceSlope (ccSites V)
          (SpinGlass.affineVariances (Sum.elim h s) (ccDirection s w) u) i) (Icc 0 1) u

def CcDerivativeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s w : Edge V → ℝ),
    (∀ i, 0 ≤ h i) → (∀ e, 0 ≤ s e) → (∀ e, 0 ≤ w e) →
    ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => free h (fun e => (1-r)*s e + r*w e))
        (varianceRate h s w u) (Icc 0 1) u

def CcLineStatement : Prop :=
  CcConcaveStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s w : Edge V → ℝ),
    (∀ i, 0 ≤ h i) → (∀ e, 0 ≤ s e) → (∀ e, 0 ≤ w e) →
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun r => free h (fun e => (1-r)*s e + r*w e))

def CcTangentStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s w : Edge V → ℝ),
    (∀ i, 0 ≤ h i) → (∀ e, 0 ≤ s e) → (∀ e, 0 ≤ w e) →
    free h w - free h s ≤ varianceRate h s w 0

end Parisi
