module
public import Parisi.GuerraFinite.Statements.Covariance
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Cascade Local

variable {V X Ω : Type} {r : ℕ}

def GFImage [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → X → ℝ) (C : X → X → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → X),
    ∃ J : Type, ∃ _ : Fintype J, ∃ (u : Ω → J → ℝ) (a : I → J → ℝ),
      Measurable u ∧ μ.map u = (iid J).toMeasure ∧
      (∀ ω i, H ω (x i) = lin (a i) (u ω)) ∧
      ∀ i j, lin (a i) (a j) = C (x i) (x j)

abbrev GFBonds (V : Type) := Edge V ⊕ Unit → ℝ
abbrev GFMarks (V : Type) (r : ℕ) := Marks r (V → ℝ)
abbrev GFCut (r : ℕ) := ∀ i : Fin r, Finset (Branches (i.val+1))
abbrev GFNodes (S : GFCut r) := Σ i : Fin r, ↥(S i)

def gfNoise (V : Type) (r : ℕ) : Measure (GFMarks V r) :=
  (markLaw (fun _ : Fin r => iid V)).toMeasure

def gfOuter (V : Type) : Measure (GFBonds V × (V → ℝ)) :=
  (iid (Edge V ⊕ Unit)).toMeasure.prod (iid V).toMeasure

instance gfNoiseProbability (V : Type) (r : ℕ) : IsProbabilityMeasure (gfNoise V r) := by
  unfold gfNoise
  infer_instance

instance gfOuterProbability (V : Type) : IsProbabilityMeasure (gfOuter V) := by
  unfold gfOuter
  infer_instance

def gfSelect (S : GFCut r) (z : GFMarks V r) (j : GFNodes S × V) : ℝ :=
  z j.1.1 j.1.2.val j.2

def gfPack {I J : Type} (x : I → ℝ) (y : J → ℝ) : I ⊕ J → ℝ := Sum.elim x y

def gfTreeRow (S : GFCut r) (d : Fin (r+1) → ℝ) (c : Spin V → V → ℝ)
    (x : GFState V r) : V ⊕ (GFNodes S × V) → ℝ :=
  gfPack (fun i => Real.sqrt (d 0) * c x.2 i)
    (fun j => if child x.1 j.1.1 = j.1.2.val then
      Real.sqrt (gfGap d j.1.1) * c x.2 j.2 else 0)

def gfWalk (v : Fin r → ℝ) (y : Fin r → V → ℝ) (i : V) : ℝ :=
  ∑ j, Real.sqrt (v j) * y j i

def gfTree [Fintype V] (d : Fin (r+1) → ℝ) (c : Spin V → V → ℝ)
    (ω : (V → ℝ) × GFMarks V r) (x : GFState V r) : ℝ :=
  ∑ i, c x.2 i *
    (Real.sqrt (d 0) * ω.1 i + gfWalk (gfGap d) (pathMarks x.1 ω.2) i)

def gfTreeCov [Fintype V] (d : Fin (r+1) → ℝ) (c : Spin V → V → ℝ)
    (x y : GFState V r) : ℝ :=
  gfShared d x.1 y.1 * lin (c x.2) (c y.2)

def gfHA [Fintype V] [DecidableEq V] (p : Parameters) (q : Fin (r+1) → UnitQ)
    (ω : (GFBonds V × (V → ℝ)) × GFMarks V r) (x : GFState V r) : ℝ :=
  lin (gfBondRow p x.2) ω.1.1 + gfTree (gfY p q) (fun _ _ => 1) (ω.1.2, ω.2) x

def gfHB [Fintype V] (p : Parameters) (q : Fin (r+1) → UnitQ) :
    (V → ℝ) × GFMarks V r → GFState V r → ℝ :=
  gfTree (gfZ p q) (fun σ i => sign (σ i))

def GFSelectStatement : Prop :=
  ∀ (V : Type) (r : ℕ) (S : GFCut r), Measurable (gfSelect (V := V) S) ∧
    (gfNoise V r).map (gfSelect S) = (iid (GFNodes S × V)).toMeasure

def GFPackStatement : Prop :=
  ∀ (I J Ω T : Type) [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ρ : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (u : Ω → I → ℝ) (v : T → J → ℝ),
    Measurable u → μ.map u = (iid I).toMeasure →
    Measurable v → ρ.map v = (iid J).toMeasure →
    Measurable (fun ω : Ω × T => gfPack (u ω.1) (v ω.2)) ∧
    (μ.prod ρ).map (fun ω => gfPack (u ω.1) (v ω.2)) = (iid (I ⊕ J)).toMeasure

def GFTreeLinearStatement : Prop :=
  ∀ (V : Type) [Fintype V] (r : ℕ) (S : GFCut r) (d : Fin (r+1) → ℝ)
    (c : Spin V → V → ℝ) (ω : (V → ℝ) × GFMarks V r) (x : GFState V r),
    (∀ i, child x.1 i ∈ S i) →
    gfTree d c ω x = lin (gfTreeRow S d c x) (gfPack ω.1 (gfSelect S ω.2))

def GFTreeGramStatement : Prop :=
  ∀ (V : Type) [Fintype V] (r : ℕ) (S : GFCut r) (d : Fin (r+1) → ℝ)
    (c : Spin V → V → ℝ), 0 ≤ d 0 → (∀ j, 0 ≤ gfGap d j) →
    ∀ x y : GFState V r, (∀ i, child x.1 i ∈ S i) →
      lin (gfTreeRow S d c x) (gfTreeRow S d c y) = gfTreeCov d c x y

def GFTreeImageStatement : Prop :=
  ∀ (V : Type) [Fintype V] (r : ℕ) (d : Fin (r+1) → ℝ) (c : Spin V → V → ℝ),
    0 ≤ d 0 → (∀ j, 0 ≤ gfGap d j) →
      GFImage ((iid V).toMeasure.prod (gfNoise V r)) (gfTree d c) (gfTreeCov d c)

def GFAddColumnsStatement : Prop :=
  GFPackStatement →
  ∀ (X J Ω T : Type) [Fintype J] [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ρ : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (a : X → J → ℝ) (H : Ω × T → X → ℝ) (C : X → X → ℝ),
    GFImage (μ.prod ρ) H C →
    GFImage (((iid J).toMeasure.prod μ).prod ρ)
      (fun ω x => lin (a x) ω.1.1 + H (ω.1.2, ω.2) x)
      (fun x y => lin (a x) (a y) + C x y)

def GFGapsStatement : Prop :=
  ∀ (r : ℕ) (p : Parameters) (q : Fin (r+1) → UnitQ), StrictMono q →
    (0 ≤ gfY p q 0 ∧ ∀ j, 0 ≤ gfGap (gfY p q) j) ∧
    (0 ≤ gfZ p q 0 ∧ ∀ j, 0 ≤ gfGap (gfZ p q) j)

def GFImageAStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (r : ℕ) (p : Parameters)
    (q : Fin (r+1) → UnitQ), StrictMono q →
    GFImage ((gfOuter V).prod (gfNoise V r)) (gfHA p q) (gfCA p q)

def GFImageBStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : ℕ) (p : Parameters)
    (q : Fin (r+1) → UnitQ), StrictMono q →
    GFImage ((iid V).toMeasure.prod (gfNoise V r)) (gfHB p q) (gfCB p q)

end Parisi
