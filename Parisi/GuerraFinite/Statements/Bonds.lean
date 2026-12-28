module
public import Parisi.GuerraFinite.Statements.Exchange

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Cascade Local

variable {V : Type} [Fintype V] [DecidableEq V]

def gfOld (p : Parameters) (h : V → ℝ) (z : Edge V → ℝ) : ℝ :=
  Real.log (partition fun σ =>
    (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e) + gfField h σ)

def gfSk (p : Parameters) (h : V → ℝ) (b : GFBonds V) : ℝ :=
  Real.log (partition fun σ => lin (gfBondRow p σ) b + gfField h σ)

def gfDiag (p : Parameters) (u : Unit → ℝ) : ℝ := Real.sqrt (p.t/2) * u ()

def GFProdSumStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (f : X → ℝ) (g : Y → ℝ),
    Integrable f μ → Integrable g ρ →
    Integrable (fun z => f z.1 + g z.2) (μ.prod ρ) ∧
    (∫ z, f z.1 + g z.2 ∂μ.prod ρ) = (∫ x, f x ∂μ) + ∫ y, g y ∂ρ

def GFLogSumIntStatement : Prop :=
  ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [Nonempty I] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Ω → I → ℝ),
    (∀ i, Integrable (fun ω => E ω i) μ) →
      Integrable (fun ω => Real.log (∑ i, Real.exp (E ω i))) μ

def GFOldIntStatement : Prop :=
  GFLogSumIntStatement → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (p : Parameters) (h : V → ℝ), Integrable (gfOld p h) (iid (Edge V)).toMeasure

def GFCommonStatement : Prop :=
  ∀ p : Parameters, Integrable (gfDiag p) (iid Unit).toMeasure ∧
    (∫ z, gfDiag p z ∂(iid Unit).toMeasure) = 0

def GFShiftPointStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (h : V → ℝ)
    (z : Edge V → ℝ) (u : Unit → ℝ), gfSk p h (gfPack z u) = gfOld p h z + gfDiag p u

def GFUnpackStatement : Prop :=
  GFPackStatement →
  ∀ (I J : Type) [Fintype I] [Fintype J] (f : (I ⊕ J → ℝ) → ℝ), Measurable f →
    let P := (iid I).toMeasure.prod (iid J).toMeasure
    let g := fun z : (I → ℝ) × (J → ℝ) => f (gfPack z.1 z.2)
    (Integrable g P → Integrable f (iid (I ⊕ J)).toMeasure) ∧
    (∫ w, f w ∂(iid (I ⊕ J)).toMeasure) = ∫ z, g z ∂P

def GFShiftStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (p : Parameters) (h : V → ℝ),
    Integrable (gfSk p h) (iid (Edge V ⊕ Unit)).toMeasure ∧
    (∫ z, gfSk p h z ∂(iid (Edge V ⊕ Unit)).toMeasure) =
      Fintype.card V * fixedPressure p h

end Parisi
