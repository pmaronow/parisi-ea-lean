module
public import Parisi.Core.Base
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Parisi.Spatial

abbrev Config (d : Dim) (L : Side) := ℕ → Spin (Torus d L)
abbrev Test (d : Dim) (L : Side) := Config d L → ℝ
abbrev Vec (d : Dim) (L : Side) := Torus d L → ℝ
abbrev Mat (d : Dim) (L : Side) := Profile (Torus d L)
abbrev Field (d : Dim) (L : Side) := Config d L → Vec d L

variable {d : Dim} {L : Side}

def First (n : ℕ) (F : Test d L) : Prop :=
  ∀ σ τ, (∀ i < n, σ i = τ i) → F σ = F τ

def AtSites (n : ℕ) (Z : Finset (Torus d L)) (F : Test d L) : Prop :=
  ∀ σ τ, (∀ i < n, ∀ x ∈ Z, σ i x = τ i x) → F σ = F τ

def UnitTest (F : Test d L) : Prop := ∀ σ, |F σ| ≤ 1

def move (σ : Config d L) (x : Torus d L) : Config d L := fun i z => σ i (x + z)

def flipped (σ : Config d L) (a : Torus d L) : Config d L := fun i z => σ i (a - z)

def swapTest (x y : Torus d L) (F : Test d L) : Test d L :=
  fun σ => F fun i => σ i ∘ Equiv.swap x y

def unit (d : Dim) (L : Side) : Torus d L := axis ⟨0, d.property⟩

def radius (x : Torus d L) : ℕ := torusDist 0 x

def lengthSq (x : Torus d L) : ℝ :=
  ∑ i, (min (x i).val (-x i).val : ℝ) ^ 2

def sizeSq (v : Vec d L) : ℝ := ∑ x, (v x) ^ 2

def ip (v w : Vec d L) : ℝ := ∑ x, v x * w x

def act (M : Mat d L) (v : Vec d L) : Vec d L := fun x => ∑ y, M x y * v y

def mul (A B : Mat d L) : Mat d L := fun x y => ∑ z, A x z * B z y

def identity (d : Dim) (L : Side) : Mat d L := fun x y => if x = y then 1 else 0

def diag (v : Vec d L) : Mat d L := fun x y => if x = y then v x else 0

def OpBound (M : Mat d L) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ v, sizeSq (act M v) ≤ a ^ 2 * sizeSq v

def RowBound (M : Mat d L) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ x, sizeSq (M x) ≤ a ^ 2

def diff (s : Torus d L) (v : Vec d L) : Vec d L := fun x => v x - v (x + s)

def eta (d : Dim) : ℝ :=
  Real.rpow (d.val : ℝ) ((-1 : ℝ) / 2) * (Real.log d.val) ^ 3

def kappa (d : Dim) : ℝ := Real.exp (-(Real.log d.val) ^ 5)

def lam (k : Torus d L) : ℝ := mean fun i => (ZMod.stdAddChar (k i)).re

def wave (k x : Torus d L) : ℂ := ∏ i, ZMod.stdAddChar (x i * k i)

def ft (v : Vec d L) (k : Torus d L) : ℂ :=
  (∑ x, (v x : ℂ) * wave k (-x)) / (Fintype.card (Torus d L) : ℂ)

def highModes (d : Dim) (L : Side) : Finset (Torus d L) :=
  Finset.univ.filter fun k => eta d < |lam k|

def rho (d : Dim) (L : Side) : ℝ :=
  ((highModes d L).card : ℝ) / Fintype.card (Torus d L)

def high (d : Dim) (L : Side) : Mat d L :=
  fun x y => (∑ k ∈ highModes d L, (wave k (x - y)).re) / Fintype.card (Torus d L)

def low (d : Dim) (L : Side) : Mat d L := identity d L - high d L

def centered (d : Dim) (L : Side) : Mat d L :=
  fun x y => high d L x y - (Fintype.card (Torus d L) : ℝ)⁻¹

def IsProjection (M : Mat d L) : Prop :=
  (∀ x y, M x y = M y x) ∧ mul M M = M ∧ OpBound M 1 ∧
  (∀ x y z, M (x + z) (y + z) = M x y) ∧
  (∀ x y, M (-x) (-y) = M x y) ∧ mul M (torusK d L) = mul (torusK d L) M

def SpectrumFacts (d : Dim) (L : Side) : Prop :=
  let K := torusK d L
  let P := high d L
  let Q := low d L
  let D := centered d L
  (1 / (2 * (d.val : ℝ)) ≤ eta d ∧ eta d < 1 / 2) ∧
  (∀ v : Vec d L, ∑ k, ‖ft v k‖ ^ 2 = mean (fun x => v x ^ 2)) ∧
  (∀ (v : Vec d L) (k s : Torus d L),
    ft (act K v) k = (lam k : ℂ) * ft v k ∧
    ft (diff s v) k = (1 - wave k s) * ft v k ∧
    ft (act P v) k = if k ∈ highModes d L then ft v k else 0) ∧
  IsProjection P ∧ IsProjection Q ∧ IsProjection D ∧
  (∀ x, P x x = rho d L ∧ ∑ y, D x y = 0) ∧
  (0 : Torus d L) ∈ highModes d L ∧ OpBound K 1 ∧ OpBound (mul K Q) (eta d) ∧
  RowBound P (Real.sqrt (rho d L)) ∧
  rho d L ≤ 2 * Real.exp (-(Real.log d.val) ^ 6 / 2)

def raw (s : Torus d L) (a b : ℕ) : Field d L :=
  fun σ => diff s (act (torusK d L) (u σ a b))

def phiDiff (s : Torus d L) (a b : ℕ) : Field d L := fun σ => diff s (u σ a b)

def row (s : Torus d L) (a b : ℕ) : Field d L := fun σ x =>
  raw s a b σ x + torusK d L 0 s * phiDiff s a b σ x

def highField (s : Torus d L) (a b : ℕ) : Field d L :=
  fun σ => act (high d L) (raw s a b σ)

def grad (d : Dim) (L : Side) : Field d L := raw (unit d L) 0 1
def gradLo (d : Dim) (L : Side) : Field d L := fun σ => act (low d L) (grad d L σ)
def gradHi (d : Dim) (L : Side) : Field d L := highField (unit d L) 0 1

end Parisi.Spatial
