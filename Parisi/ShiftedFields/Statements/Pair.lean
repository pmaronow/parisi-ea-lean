module
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {I : Type}

def sfCoeffs (γ u : ℝ) (fresh bond : Bool) : ℝ × ℝ :=
  if fresh then
    if bond then (u / (γ + u) * Real.sqrt (γ + u), Real.sqrt (γ * u / (γ + u)))
    else (Real.sqrt (γ + u), 0)
  else
    if bond then (0, Real.sqrt u) else (Real.sqrt γ, Real.sqrt u)

def sfSite : I ⊕ I → I := Sum.elim id id

def sfBond : I ⊕ I → Bool := Sum.elim (fun _ => false) (fun _ => true)

def sfRow [DecidableEq I] (i : I) (c : ℝ × ℝ) : I ⊕ I → ℝ :=
  Sum.elim (fun j => if j = i then c.1 else 0) (fun j => if j = i then c.2 else 0)

def sfMatrix [DecidableEq I] (γ : ℝ) (v : I → ℝ) (fresh : Bool) (k : I ⊕ I) : I ⊕ I → ℝ :=
  sfRow (sfSite k) (sfCoeffs γ (v (sfSite k)) fresh (sfBond k))

def sfSplit (x : I ⊕ I → ℝ) : (I → ℝ) × (I → ℝ) :=
  (fun j => x (.inl j), fun j => x (.inr j))

def sfRowEvalStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (i : I) (c : ℝ × ℝ) (z : I ⊕ I → ℝ),
    lin (sfRow i c) z = c.1 * z (.inl i) + c.2 * z (.inr i)

def sfSiteGramStatement : Prop :=
  ∀ (γ u : ℝ), 0 < γ → 0 ≤ u → ∀ (b c : Bool),
    let p := sfCoeffs γ u false b
    let q := sfCoeffs γ u false c
    let r := sfCoeffs γ u true b
    let s := sfCoeffs γ u true c
    p.1 * q.1 + p.2 * q.2 = r.1 * s.1 + r.2 * s.2

def sfGramStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (γ : ℝ) (v : I → ℝ),
    0 < γ → (∀ i, 0 ≤ v i) → ∀ i j,
    lin (sfMatrix γ v false i) (sfMatrix γ v false j) =
      lin (sfMatrix γ v true i) (sfMatrix γ v true j)

def sfPairImagesStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (γ : ℝ) (v : I → ℝ),
    sfSplit ∘ (fun z i => lin (sfMatrix γ v false i) z) = shiftedPair γ v ∧
    sfSplit ∘ (fun z i => lin (sfMatrix γ v true i) z) = regressedPair γ v

def sfSplitLawStatement : Prop :=
  ∀ (I : Type) [Fintype I] (A B : I ⊕ I → I ⊕ I → ℝ),
    let P := iid (I ⊕ I)
    let f := fun z i => lin (A i) z
    let g := fun z i => lin (B i) z
    P.map f = P.map g →
    Measurable (sfSplit ∘ f) ∧ Measurable (sfSplit ∘ g) ∧
    P.map (sfSplit ∘ f) = P.map (sfSplit ∘ g)

def sfPairLawStatement : Prop :=
  GaussianStatement → ∀ (I : Type) [Fintype I] (γ : ℝ) (v : I → ℝ),
    0 < γ → (∀ j, 0 ≤ v j) →
    Measurable (shiftedPair γ v) ∧ Measurable (regressedPair γ v) ∧
    (iid (I ⊕ I)).map (shiftedPair γ v) = (iid (I ⊕ I)).map (regressedPair γ v)

end Parisi
