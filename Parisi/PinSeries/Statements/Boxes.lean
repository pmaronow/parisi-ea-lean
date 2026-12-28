module
public import Parisi.PinSeries.Statements.Finite

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical
namespace Parisi
open Spatial Contracts Cascade

def psBox (d : Dim) (r : ℕ) : Finset (Leaves d) :=
  Fintype.piFinset fun _ => Finset.range (r+1)

def psPrefixes (d : Dim) (r : ℕ) (j : Fin (depth d)) : Finset (Branches (j.val+1)) :=
  (psBox d r).image fun l => child l j

abbrev PsLeaf (d : Dim) (r : ℕ) := ↥(psBox d r)
abbrev PsMarks (d : Dim) (L : Side) := Marks (depth d) (Vec d L)
abbrev PsIndex (d : Dim) (L : Side) (r : ℕ) :=
  Σ j : Fin (depth d), ↥(psPrefixes d r j) × Torus d L
abbrev PsCoord (d : Dim) (L : Side) (r : ℕ) :=
  Features (Torus d L) ⊕ PsIndex d L r

variable {d : Dim} {L : Side} {r : ℕ}

def psBoxMass (r : ℕ) (w : Law (Leaves d)) : ℝ :=
  ∑ α : PsLeaf d r, w.toMeasure.real {α.val}

def psWeight (r : ℕ) (w : Law (Leaves d)) (α : PsLeaf d r) : ℝ :=
  if 0 < psBoxMass r w then w.toMeasure.real {α.val} / psBoxMass r w
  else if α.val = 0 then 1 else 0

def psProjection (r : ℕ) (z : PsMarks d L) (a : PsIndex d L r) : ℝ :=
  z a.1 a.2.1.val a.2.2

def psDraw (r : ℕ) (ω : Env d L) : PsCoord d L r → ℝ :=
  Sum.elim ω.1 (psProjection r ω.2.2)

def psSplit (r : ℕ) (ω : Env d L) : Law (Leaves d) × (PsCoord d L r → ℝ) :=
  (ω.2.1, psDraw r ω)

def psTouch (B : Finset (Torus d L)) : Features (Torus d L) → Prop :=
  Sum.elim (fun x => x ∈ B) (fun e => ∃ x ∈ B, x ∈ e.val)

def psMask (r : ℕ) (B : Finset (Torus d L)) : Finset (PsCoord d L r) :=
  Finset.univ.filter (Sum.elim (psTouch B) fun a => a.2.2 ∈ B)

def psPhysical (p : Parameters) (K : Mat d L) (σ : PsSpin d L)
    (j : Features (Torus d L)) : ℝ :=
  amplitudes p K j * feature σ j

def psMarkRow (i : System) (h : PsSpin d L × PsLeaf d r) (a : PsIndex d L r) : ℝ :=
  if a.2.1.val = child h.2.val a.1 then
    amp d L i ∅ a.2.2 * Real.sqrt (delta d) * sign (h.1 a.2.2)
  else 0

def psRows (p : Parameters) (K : Mat d L) (i : System) (r : ℕ) :
    PsRows d L (PsCoord d L r) (PsLeaf d r) :=
  fun h => Sum.elim (psPhysical p K h.1) (psMarkRow i h)

def psCut (p : Parameters) (K : Mat d L) (i : System) (r : ℕ)
    (a : Law (Leaves d) × (PsCoord d L r → ℝ)) : PsLaw d L :=
  psG (psRows p K i r) (psWeight r a.1) a.2

def psBoxLaw (d : Dim) (L : Side) (r : ℕ) :
    Measure (Law (Leaves d) × (PsCoord d L r → ℝ)) :=
  (weightLaw (exponent d)).toMeasure.prod (iid (PsCoord d L r)).toMeasure

def PsBoxBaseStatement : Prop :=
  ∀ (d : Dim) (r : ℕ) (w : Law (Leaves d)), psBase (psWeight r w) ∧ ∑ α, psWeight r w α = 1

def PsProfileStatement : Prop :=
  TorusProfileStatement → ∀ (_p : Parameters) (d : Dim) (L : Side)
    (x s : Torus d L) (θ : ℝ), θ ∈ Icc (0:ℝ) 1 →
    ValidProfile (swappedProfile x s θ) ∧ ∀ y, (∑ z, swappedProfile x s θ y z) = 1

def PsEdgeRowStatement : Prop :=
  ∀ (d : Dim) (L : Side) (K : Mat d L), ValidProfile K →
    ∀ x : Torus d L, (∑ e : Edge (Torus d L), if x ∈ e.val then edgeEntry K e else 0) =
      ∑ y, K x y

def PsEdgeMaskStatement : Prop :=
  PsEdgeRowStatement → ∀ (d : Dim) (L : Side) (K : Mat d L), ValidProfile K →
    (∀ x, (∑ y, K x y) = 1) → ∀ B : Finset (Torus d L),
      (∑ e : Edge (Torus d L), if ∃ x ∈ B, x ∈ e.val then edgeEntry K e else 0) ≤ B.card

def PsPhysicalStatement : Prop :=
  PsEdgeRowStatement → PsEdgeMaskStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L), ValidProfile K →
    (∀ x, (∑ y, K x y) = 1) → ∀ (B : Finset (Torus d L)) (σ : PsSpin d L),
      (∑ j, if psTouch B j then psPhysical p K σ j ^ 2 else 0) ≤
        B.card * (p.t + p.γ)

def PsMarkEnergyStatement : Prop :=
  AuxKernelStatement → ∀ (_p : Parameters) (d : Dim) (L : Side) (r : ℕ)
    (i : System) (B : Finset (Torus d L)) (h : PsSpin d L × PsLeaf d r),
      (∑ a : PsIndex d L r, if a.2.2 ∈ B then psMarkRow i h a ^ 2 else 0) ≤ B.card

def PsTotalEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (r : ℕ) (K : Mat d L)
    (i : System) (B : Finset (Torus d L)) (h : PsSpin d L × PsLeaf d r),
    (∑ j, if psTouch B j then psPhysical p K h.1 j ^ 2 else 0) ≤ B.card * (p.t + p.γ) →
    (∑ a : PsIndex d L r, if a.2.2 ∈ B then psMarkRow i h a ^ 2 else 0) ≤ B.card →
    psEnergy (psMask r B) (psRows p K i r h) ≤ B.card * (p.t + p.γ + 1)

def PsExteriorRowsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (r : ℕ) (K : Mat d L)
    (i : System) (B : Finset (Torus d L)),
    psExteriorRows (psRows p K i r) (psMask r B) B

def PsProjectLevelStatement : Prop :=
  ∀ (d : Dim) (L : Side) (r : ℕ) (j : Fin (depth d)),
    MeasurePreserving
      (fun z : Branches (j.val+1) → Vec d L =>
        fun a : ↥(psPrefixes d r j) × Torus d L => z a.1.val a.2)
      (Measure.infinitePi fun _ : Branches (j.val+1) => (iid (Torus d L)).toMeasure)
      (iid (↥(psPrefixes d r j) × Torus d L)).toMeasure

def PsProjectMarksStatement : Prop :=
  ∀ (d : Dim) (L : Side) (r : ℕ),
    MeasurePreserving (psProjection (d := d) (L := L) r)
      (markLaw (r := depth d) (fun _ => iid (Torus d L))).toMeasure
      (iid (PsIndex d L r)).toMeasure

def PsProjectRuleStatement : Prop :=
  PsProjectLevelStatement → PsProjectMarksStatement

def PsReorderStatement : Prop :=
  ∀ (U V W : Type) [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure U) (ν : Measure V) (κ : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ],
    MeasurePreserving (fun a : U × V × W => (a.2.1, a.1, a.2.2))
      (μ.prod (ν.prod κ)) (ν.prod (μ.prod κ))

def PsJoinStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J],
    MeasurePreserving (fun a : (I → ℝ) × (J → ℝ) => Sum.elim a.1 a.2)
      ((iid I).toMeasure.prod (iid J).toMeasure) (iid (I ⊕ J)).toMeasure

def PsSplitStatement : Prop :=
  ∀ (d : Dim) (L : Side) (r : ℕ),
    MeasurePreserving (psSplit (d := d) (L := L) r) (ambient d L) (psBoxLaw d L r)

def PsSplitRuleStatement : Prop :=
  PsProjectMarksStatement → PsReorderStatement → PsJoinStatement → PsSplitStatement

def PsWeightMeasurableStatement : Prop :=
  ∀ (d : Dim) (r : ℕ) (α : PsLeaf d r), Measurable (fun w : Law (Leaves d) => psWeight r w α)

def PsCutMeasurableStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (r : ℕ) (K : Mat d L) (i : System)
    (B : Finset (Torus d L)),
    Measurable (psCut p K i r) ∧ Measurable (fun a => pinned (psCut p K i r a) B)

def PsCutMeasurableRuleStatement : Prop :=
  SpinKernelStatement → PsWeightMeasurableStatement → PsCutMeasurableStatement

end Parisi
