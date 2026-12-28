module
public import Parisi.SwapRemainder.Statements.Base

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def sRMaskMove (sw : Bool) (b s y : Torus d L) (σ : Config d L) : Config d L :=
  if sw then fun t => σ t ∘ Equiv.swap (y+b) (y+b+s) else σ

def sRMaskFlag (Z : Finset (Torus d L)) (b s z : Torus d L) : ℝ :=
  if z+b ∈ Z ∨ z+b+s ∈ Z then 1 else 0

abbrev sRMaskBad (B : Finset (Torus d L)) (b s x y : Torus d L) : Prop :=
  y+b ∈ shiftPins x B ∨ y+b+s ∈ shiftPins x B

def sRMaskTest (N : Node d L) (F : Form d L) (B : Finset (Torus d L))
    (n k : ℕ) (b s x y : Torus d L) : Test d L := fun σ =>
  if sRMaskBad B b s x y then 0 else
    sRHits n k B σ x * interaction N F.value x y σ

def sRMaskOutput (N : Node d L) (F : Form d L) (B : Finset (Torus d L))
    (n k : ℕ) (b s : Torus d L) (sw : Bool) : Spatial.Field d L :=
  fun σ y => ∑ x, sRMaskTest N F B n k b s x y (sRMaskMove sw b s y σ)

def sRMaskBase (N : Node d L) (b s : Torus d L) (sw : Bool) (σ : Config d L) : Mat d L :=
  fun x y => matrix N.chain (sRMaskMove sw b s y σ) false x y

def sRMaskMatrix (M : Mat d L) (F : Form d L) (B : Finset (Torus d L))
    (b s : Torus d L) (sw : Bool) (σ : Config d L) : Mat d L :=
  fun x y => if sRMaskBad B b s x y then 0 else F.value (sRMaskMove sw b s y σ) x * M x y

def sRMaskScale (A : ℕ) (d : Dim) : Prop :=
  0 ≤ eta d ∧ ∀ m q n v R j : ℕ, extended d A m q n v R → smallSite d v (4*m) →
    j ≤ 4*m → (2:ℝ)^j / d.val * (2 * (q:ℝ) + 4 * (v:ℝ)) ≤ eta d

def SRMaskPowersStatement : Prop :=
  ∀ (d : Dim) (A m q n v R j : ℕ), extended d A m q n v R → smallSite d v (4*m) →
    j ≤ 4*m → (2:ℝ)^j / d.val * (2 * (q:ℝ) + 4 * (v:ℝ)) ≤
      8 * (A:ℝ) * Real.rpow d.val (1/4:ℝ) / d.val

def SRMaskThresholdStatement : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ᶠ d : Dim in atTop,
    0 ≤ eta d ∧ 8 * (A:ℝ) * Real.rpow d.val (1/4:ℝ) / d.val ≤ eta d

def SRMaskScaleStatement : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ᶠ d : Dim in atTop, sRMaskScale A d

def SRMaskCountStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Z : Finset (Torus d L)) (b s : Torus d L),
    (∑ z, sRMaskFlag Z b s z) ≤ 2 * (Z.card:ℝ) ∧
    ∀ x y, sRMaskBad Z b s x y → sRMaskFlag Z b s (y-x) = 1

def SRMaskAtomStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Atom d L) (n : ℕ),
    UnitTest a.test → AtSites n a.offsets a.test →
    ∀ (b s : Torus d L) (sw : Bool) (σ : Config d L) (x y : Torus d L),
      |a.test (move (sRMaskMove sw b s y σ) x) - a.test (move σ x)| ≤
        2 * sRMaskFlag a.offsets b s (y-x)

def sRMaskVariation (F : Form d L) (v : ℕ) (b s : Torus d L) (sw : Bool)
    (σ : Config d L) : Prop :=
  ∃ g : Vec d L, (∀ z, 0 ≤ g z) ∧ (∑ z, g z) ≤ 4 * (v:ℝ) ∧
    ∀ x y, |F.value (sRMaskMove sw b s y σ) x - F.value σ x| ≤ g (y-x)

def SRMaskListStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (v : ℕ) (b s : Torus d L)
    (sw : Bool) (σ : Config d L), F.mass ≤ 1 →
    (∀ a ∈ F.atoms, (∑ z, sRMaskFlag a.offsets b s z) ≤ 2 * (v:ℝ) ∧
      ∀ x y, |a.test (move (sRMaskMove sw b s y σ) x) - a.test (move σ x)| ≤
        2 * sRMaskFlag a.offsets b s (y-x)) →
    sRMaskVariation F v b s sw σ

def SRMaskVariationStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (n R v : ℕ) (b s : Torus d L)
    (sw : Bool) (σ : Config d L), F.Small n R → F.width ≤ v →
    sRMaskVariation F v b s sw σ

def SRMaskErrorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M : Mat d L) (F : Form d L) (B : Finset (Torus d L))
    (b s : Torus d L) (sw : Bool) (σ : Config d L) (a : ℝ) (v : ℕ),
    0 ≤ a → (∀ x y, |M x y| ≤ a) → (∀ x, |F.value σ x| ≤ 1) →
    (∑ z, sRMaskFlag B b s z) ≤ 2 * (B.card:ℝ) →
    (∀ x y, sRMaskBad B b s x y → sRMaskFlag B b s (y-x) = 1) →
    sRMaskVariation F v b s sw σ →
    ∃ h : Vec d L, (∑ z, h z) ≤ a * (2 * (B.card:ℝ) + 4 * (v:ℝ)) ∧
      ∀ x y, |sRMaskMatrix M F B b s sw σ x y - F.value σ x * M x y| ≤ h (y-x)

def SRMaskSchurStatement : Prop :=
  ∀ (d : Dim) (L : Side) (E : Mat d L) (h : Vec d L) (t : ℝ),
    0 ≤ t → (∑ z, h z) ≤ t → (∀ x y, |E x y| ≤ h (y-x)) → OpBound E t

def SRMaskPerturbStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M D : Mat d L) (f : Vec d L) (a t : ℝ),
    OpBound M a → a ≤ 3*t → (∀ x, |f x| ≤ 1) →
    OpBound (fun x y => D x y - f x * M x y) t → OpBound D (4*t)

def SRMaskOperatorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M : Mat d L) (F : Form d L) (B : Finset (Torus d L))
    (b s : Torus d L) (sw : Bool) (σ : Config d L) (n R v : ℕ) (a c t : ℝ),
    F.Small n R → F.width ≤ v → (∀ x, |F.value σ x| ≤ 1) →
    0 ≤ a → (∀ x y, |M x y| ≤ a) → OpBound M c → c ≤ 3*t →
    0 ≤ t → a * (2 * (B.card:ℝ) + 4 * (v:ℝ)) ≤ t →
    OpBound (sRMaskMatrix M F B b s sw σ) (4*t)

def sRMaskStable (B : Finset (Torus d L)) (n k : ℕ) (b s : Torus d L) : Prop :=
  ∀ (sw : Bool) (σ : Config d L) (x y : Torus d L), ¬ sRMaskBad B b s x y →
    sRHits n k B (sRMaskMove sw b s y σ) x = sRHits n k B σ x

def SRMaskHitsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (n k : ℕ) (b s : Torus d L),
    FieldFirst (n+k) (sRHits n k B) ∧ sRMaskStable B n k b s

def SRMaskSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (F : Form d L) (B : Finset (Torus d L))
    (n k : ℕ) (b s : Torus d L),
    FieldFirst (n+k) (sRHits n k B) → FieldFirst n F.value → FieldFirst n N.input.value →
    (∀ x y, First n (fun σ => matrix N.chain σ false x y)) →
    (∀ x y, First (n+k) (sRMaskTest N F B n k b s x y)) ∧
    ∀ sw, FieldFirst (n+k) (sRMaskOutput N F B n k b s sw)

def SRMaskAverageStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (N : Node d L) (F : Form d L)
    (B : Finset (Torus d L)) (m n k : ℕ) (b s : Torus d L),
    sRLinear p d L i → 4 ≤ m → 1 ≤ n → s ≠ 0 →
    (∀ x y, First (n+k) (sRMaskTest N F B n k b s x y)) →
    pinTail p i B n m N F b s k = bin n k *
      |mean (fun y => taylorTail p i m (y+b) s (fun σ => sRMaskOutput N F B n k b s false σ y))|

def SRMaskEvaluateStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (F : Form d L) (B : Finset (Torus d L))
    (n k : ℕ) (b s : Torus d L) (sw : Bool) (σ : Config d L),
    sRMaskStable B n k b s → (∀ τ y, |N.input.value τ y| ≤ 1) →
    let D := sRMaskMatrix (sRMaskBase N b s sw σ) F B b s sw σ
    sizeSq (sRMaskOutput N F B n k b s sw σ) ≤ sizeSq (act (sRTranspose D) (sRHits n k B σ))

def SRMaskNormStatement : Prop :=
  ∀ (A : ℕ) (d : Dim) (L : Side) (p : Parameters) (i : System),
    sRMaskScale A d → chainFacts d L → sRChainTools p d L i →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L)
      (B : Finset (Torus d L)) (F : Form d L), orientedPin N A m n v R b s B F →
    ∀ (k : ℕ) (sw : Bool), FieldFirst (n+k) (sRHits n k B) → sRMaskStable B n k b s →
      FieldFirst (n+k) (sRMaskOutput N F B n k b s sw) →
      rms p i (sRMaskOutput N F B n k b s sw) ≤ 4 * eta d * rms p i (sRHits n k B)

def SRMaskApplyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (C : ℝ)
    (m n k R : ℕ) (b s : Torus d L) (U W I : Spatial.Field d L),
    0 < C → 4 ≤ m → 1 ≤ n → s ≠ 0 → radius s ≤ 3*R → 0 ≤ eta d →
    sRFinite (expect (d := d) (L := L) p i ∅) → tailFacts p C d L i →
    FieldFirst (n+k) U → FieldFirst (n+k) W → FieldFirst (n+k) I →
    (∀ σ y, oneSwap b s y (fun τ => U τ y) σ = W σ y) →
    rms p i U ≤ 4 * eta d * rms p i I → rms p i W ≤ 4 * eta d * rms p i I →
    bin n k * |mean (fun y => taylorTail p i m (y+b) s (fun σ => U σ y))| ≤
      bin n k * wordCost C (n+k) m * (1 + 3 * (R:ℝ))^m *
        (hMoment p d L i m * (8 * eta d * rms p i I))

def SRMaskStatement : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ᶠ d : Dim in atTop,
    ∀ (p : Parameters) (C : ℝ) (L : Side) (i : System), 0 < C →
      chainFacts d L → sRPathLaw p d L i → sRLinear p d L i →
      sRChainTools p d L i → tailFacts p C d L i → sRSinglePin p C A d L i

end Parisi
