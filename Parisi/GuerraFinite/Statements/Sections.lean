module
public import Parisi.GuerraFinite.Statements.Bonds
public import Parisi.GuerraFinite.Statements.Corrections

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Cascade Contracts

def gfSpinZ {V : Type} [Fintype V] [DecidableEq V] (h : V → ℝ) (f : Spin V → ℝ) : ℝ :=
  partition fun σ => f σ + gfField h σ

def GFSpinRefStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (f : Spin V → ℝ),
    Integrable (fun σ => Real.exp (f σ)) (boltzmann (gfField h)).toMeasure ∧
    (∫ σ, Real.exp (f σ) ∂(boltzmann (gfField h)).toMeasure) =
      gfSpinZ h f / partition (gfField h)

def GFLeafIntStatement : Prop :=
  GFSpinRefStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (h : V → ℝ)
    (w : Law (Branches r)) (H : GFState V r → ℝ) (F : Branches r → ℝ) (c : ℝ),
    Integrable (fun α => Real.exp (F α)) w.toMeasure →
    (∀ α, gfSpinZ h (fun σ => H (α, σ)) = Real.exp (c + F α)) →
    Integrable (fun x => Real.exp (H x)) (gfRef h w) ∧
    (∫ x, Real.exp (H x) ∂gfRef h w) =
      Real.exp c * (∫ α, Real.exp (F α) ∂w.toMeasure) / partition (gfField h)

def GFLeafLiftStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (h : V → ℝ)
    (w : Law (Branches r)) (H : GFState V r → ℝ) (F : Branches r → ℝ) (c : ℝ),
    Integrable (fun α => Real.exp (F α)) w.toMeasure →
    0 < (∫ α, Real.exp (F α) ∂w.toMeasure) →
    (∀ α, gfSpinZ h (fun σ => H (α, σ)) = Real.exp (c + F α)) →
    Real.log (∫ x, Real.exp (H x) ∂gfRef h w) =
      c + Real.log (∫ α, Real.exp (F α) ∂w.toMeasure) - gfBase h

def GFAtSectionStatement : Prop :=
  GaussianStatement → ScalarSmoothingStatement → CascadeMarkingStatement →
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] (r : ℕ) (h : V → ℝ)
    (H : Ω × GFMarks V r → GFState V r → ℝ) (m v : Fin r → ℝ) (f : ℝ → ℝ),
    ValidLevels m → (∀ j, 0 ≤ v j) → LipschitzWith 1 f →
    ∀ (a : Ω) (x : V → ℝ) (c : ℝ),
      (∀ z α, gfSpinZ h (fun σ => H (a, z) (α, σ)) =
        Real.exp (c + gfPay v f x (pathMarks α z))) →
      gfSection h m H a = c + gfSiteSum (gfRoll r m v f) x - gfBase h

def GFSpinProductStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → ℝ),
    partition (gfField x) = Real.exp (gfSiteSum terminal x)

def GFSpinAStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (p : Parameters)
    (q : Fin (r+1) → UnitQ) (h : V → ℝ) (a : GFBonds V × (V → ℝ))
    (z : GFMarks V r) (α : Branches r),
    gfSpinZ h (fun σ => gfHA p q (a, z) (α, σ)) =
      Real.exp (gfSk p h a.1 + gfPay (gfGap (gfY p q)) id
        (gfShift (gfY p q 0) 0 a.2) (pathMarks α z))

def GFSpinBStatement : Prop :=
  GFSpinProductStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (p : Parameters)
    (q : Fin (r+1) → UnitQ) (h a : V → ℝ) (z : GFMarks V r) (α : Branches r),
    gfSpinZ h (fun σ => gfHB p q (a, z) (α, σ)) =
      Real.exp (0 + gfPay (gfGap (gfZ p q)) terminal
        (gfShift (gfZ p q 0) h a) (pathMarks α z))

def GFSectionAStatement : Prop :=
  GaussianStatement → ScalarSmoothingStatement → CascadeMarkingStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (p : Parameters)
    (q : Fin (r+1) → UnitQ) (h : V → ℝ) (m : Fin r → ℝ),
    StrictMono q → ValidLevels m → ∀ a : GFBonds V × (V → ℝ),
    gfSection h m (gfHA p q) a =
      gfSk p h a.1 + gfSiteSum (gfRoll r m (gfGap (gfY p q)) id)
        (gfShift (gfY p q 0) 0 a.2) - gfBase h

def GFSectionBStatement : Prop :=
  GaussianStatement → ScalarSmoothingStatement → CascadeMarkingStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (p : Parameters)
    (q : Fin (r+1) → UnitQ) (h : V → ℝ) (m : Fin r → ℝ),
    StrictMono q → ValidLevels m → ∀ a : V → ℝ,
    gfSection h m (gfHB p q) a =
      gfSiteSum (gfRoll r m (gfGap (gfZ p q)) terminal)
        (gfShift (gfZ p q 0) h a) - gfBase h

end Parisi
