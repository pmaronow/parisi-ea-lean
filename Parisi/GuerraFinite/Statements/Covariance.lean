module
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Cascade

abbrev GFState (V : Type) (r : ℕ) := Branches r × Spin V

variable {V : Type} {r : ℕ}

def gfOverlap [Fintype V] (σ τ : Spin V) : ℝ :=
  mean fun i => sign (σ i) * sign (τ i)

def gfBondRow [Fintype V] (p : Parameters) (σ : Spin V) : Edge V ⊕ Unit → ℝ :=
  Sum.elim (fun e => Real.sqrt (p.t / Fintype.card V) * edgeSign σ e)
    (fun _ => Real.sqrt (p.t/2))

def gfGap (d : Fin (r+1) → ℝ) (j : Fin r) : ℝ := d j.succ - d j.castSucc

def gfShared (d : Fin (r+1) → ℝ) (α β : Branches r) : ℝ :=
  d 0 + ∑ i : Fin r, if child α i = child β i then gfGap d i else 0

def gfY (p : Parameters) (q : Fin (r+1) → UnitQ) (j : Fin (r+1)) : ℝ :=
  p.t * (q j).val ^ 2 / 2

def gfZ (p : Parameters) (q : Fin (r+1) → UnitQ) (j : Fin (r+1)) : ℝ :=
  p.t * (q j).val

def gfTop (q : Fin (r+1) → UnitQ) : ℝ := (q (Fin.last r)).val

def gfCA [Fintype V] (p : Parameters) (q : Fin (r+1) → UnitQ)
    (x y : GFState V r) : ℝ :=
  Fintype.card V * p.t / 2 * (gfOverlap x.2 y.2 ^ 2 + depthValue q x.1 y.1 ^ 2)

def gfCB [Fintype V] (p : Parameters) (q : Fin (r+1) → UnitQ)
    (x y : GFState V r) : ℝ :=
  Fintype.card V * p.t * gfOverlap x.2 y.2 * depthValue q x.1 y.1

def gfDA (V : Type) [Fintype V] (p : Parameters) (q : Fin (r+1) → UnitQ) : ℝ :=
  Fintype.card V * p.t / 2 * (1 + gfTop q ^ 2)

def gfDB (V : Type) [Fintype V] (p : Parameters) (q : Fin (r+1) → UnitQ) : ℝ :=
  Fintype.card V * p.t * gfTop q

def gfCost (V : Type) [Fintype V] (p : Parameters) (q : Fin (r+1) → UnitQ) : ℝ :=
  Fintype.card V * p.t / 2 * (1 - gfTop q) ^ 2

def GFEdgeSquareStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (σ τ : Spin V),
    2 * (∑ e : Edge V, edgeSign σ e * edgeSign τ e) =
      (∑ i, sign (σ i) * sign (τ i)) ^ 2 - (Fintype.card V : ℝ)

def GFBondScaleStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (σ τ : Spin V),
    (∑ j, gfBondRow p σ j * gfBondRow p τ j) =
      p.t / Fintype.card V * (∑ e : Edge V, edgeSign σ e * edgeSign τ e) + p.t/2

def GFCompletedGramStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (p : Parameters) (σ τ : Spin V),
    (∑ j, gfBondRow p σ j * gfBondRow p τ j) =
      Fintype.card V * p.t / 2 * gfOverlap σ τ ^ 2

def GFChildBlockStatement : Prop :=
  ∀ (r : ℕ) (α β : Branches r), ∃ k : Fin (r+1),
    ∀ i : Fin r, child α i = child β i ↔ i.val < k.val

def GFTelescopeStatement : Prop :=
  ∀ (r : ℕ) (d : Fin (r+1) → ℝ) (k : Fin (r+1)),
    d 0 + (∑ i : Fin r, if i.val < k.val then gfGap d i else 0) = d k

def GFPrefixStatement : Prop :=
  ∀ (r : ℕ) (α β : Branches r), ∃ k : Fin (r+1),
    ∀ d : Fin (r+1) → ℝ, gfShared d α β = d k

def GFSharedValuesStatement : Prop :=
  ∀ (r : ℕ) (p : Parameters) (q : Fin (r+1) → UnitQ) (α β : Branches r),
    gfShared (gfY p q) α β = p.t * depthValue q α β ^ 2 / 2 ∧
    gfShared (gfZ p q) α β = p.t * depthValue q α β

def GFCovOrderStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : ℕ) (p : Parameters) (q : Fin (r+1) → UnitQ),
    (∀ x y : GFState V r,
      gfCA p q x y - gfCB p q x y =
        Fintype.card V * p.t / 2 * (gfOverlap x.2 y.2 - depthValue q x.1 y.1) ^ 2) ∧
    (∀ x y : GFState V r, gfCB p q x y ≤ gfCA p q x y) ∧
    ∀ x : GFState V r, gfCA p q x x = gfDA V p q ∧ gfCB p q x x = gfDB V p q ∧
      gfCA p q x x - gfCB p q x x ≤ gfCost V p q

end Parisi
