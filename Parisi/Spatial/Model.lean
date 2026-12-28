module
public import Parisi.Spatial.Spectrum
public import Parisi.Cascade.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Parisi.Cascade
namespace Parisi.Spatial

inductive System
  | original
  | auxiliary
  deriving DecidableEq

def depth (d : Dim) : ℕ := ⌈(kappa d)⁻¹⌉₊ - 1
def levels (d : Dim) : ℕ := depth d + 1
def delta (d : Dim) : ℝ := kappa d / levels d
def exponent (d : Dim) (i : Fin (depth d)) : ℝ := ((i.val : ℝ) + 1) / levels d

abbrev Leaves (d : Dim) := Branches (depth d)
abbrev Tree (d : Dim) (L : Side) := Law (Leaves d) × Marks (depth d) (Vec d L)
abbrev Env (d : Dim) (L : Side) := Noise (Torus d L) × Tree d L
abbrev Path (d : Dim) (L : Side) := Fin (depth d) → Vec d L

def treeLaw (d : Dim) (L : Side) : Measure (Tree d L) :=
  markedLaw (exponent d) (fun _ => iid (Torus d L))

def ambient (d : Dim) (L : Side) : Measure (Env d L) :=
  (iid (Features (Torus d L))).toMeasure.prod (treeLaw d L)

variable {d : Dim} {L : Side}

def pathAt (z : Path d L) (k : ℕ) : Vec d L :=
  fun x => Real.sqrt (delta d) * ∑ i, if i.val < k then z i x else 0

def leafField (τ : Tree d L) (α : Leaves d) : Vec d L :=
  pathAt (pathMarks α τ.2) (depth d)

def amp (d : Dim) (L : Side) (i : System) (removed : Finset (Torus d L)) : Vec d L :=
  fun x => if i = .original ∨ x ∈ removed then 0 else 1

def twist (a y : Vec d L) (σ : Spin (Torus d L)) : ℝ :=
  ∑ x, a x * y x * sign (σ x)

def extra (a : Vec d L) (τ : Tree d L) (σ : Spin (Torus d L)) : ℝ :=
  ∫ α, Real.exp (twist a (leafField τ α) σ) ∂τ.1.toMeasure

def auxSpin (p : Parameters) (K : Mat d L) (a : Vec d L) :
    SpinKernel (Torus d L) (Env d L) :=
  ⟨fun ω σ => profileEnergy p K ω.1 σ + Real.log (extra a ω.2 σ)⟩

def markedAverage (p : Parameters) (K : Mat d L) (a : Vec d L)
    (B : Finset (Torus d L)) (F : Noise (Torus d L) → Test d L) : ℝ :=
  ∫ ω, ∫ σ, F ω.1 σ ∂(replicas ((auxSpin p K a).conditionPlus B ω)).toMeasure ∂ambient d L

def expect (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Test d L) : ℝ :=
  markedAverage p (torusK d L) (amp d L i ∅) B (fun _ => F)

def normSq (p : Parameters) (i : System) (F : Field d L) : ℝ :=
  mean (fun x => expect p i ∅ fun σ => F σ x ^ 2)

def rms (p : Parameters) (i : System) (F : Field d L) : ℝ := Real.sqrt (normSq p i F)

def g (p : Parameters) (d : Dim) (L : Side) (i : System) : ℝ :=
  expect p i ∅ (fun σ => gradHi d L σ 0 ^ 2)

def density (p : Parameters) (i : System) (k : Torus d L) : ℝ :=
  expect p i ∅ (fun σ => ‖ft (act (torusK d L) (u σ 0 1)) k‖ ^ 2)

def swappedProfile (x s : Torus d L) (θ : ℝ) : Mat d L :=
  let π := Equiv.swap x (x + s)
  fun z w => (1-θ) * torusK d L z w + θ * torusK d L (π z) (π w)

def along (p : Parameters) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L) (F : Test d L) (θ : ℝ) : ℝ :=
  markedAverage p (swappedProfile x s θ) (amp d L i ∅) B (fun _ => F)

def pairScore (x s : Torus d L) (σ : Config d L) (a b : ℕ) : ℝ :=
  -(phiDiff s a b σ x * row s a b σ x)

def score (n : ℕ) (x s : Torus d L) : Test d L := fun σ =>
  (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, pairScore x s σ a b)
    - n * (∑ a ∈ Finset.range n, pairScore x s σ a n)
    + ((n + 1).choose 2 : ℝ) * pairScore x s σ n (n+1)

def rowMoment (p : Parameters) (i : System) (m : ℕ) (s : Torus d L) : ℝ :=
  expect p i ∅ (fun σ => |row s 0 1 σ 0| ^ (2*m))

def hMoment (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) : ℝ :=
  Real.rpow d.val (-(m : ℝ)) + Real.sqrt (rowMoment p i m (unit d L))

def auxFacts (p : Parameters) (d : Dim) (L : Side) : Prop :=
  levels d = ⌈(kappa d)⁻¹⌉₊ ∧ 0 < delta d ∧ ValidLevels (exponent d) ∧
  (depth d : ℝ) * delta d < kappa d ∧
  (∀ a : Vec d L, ∀ᵐ τ ∂treeLaw d L, ∀ σ,
    Integrable (fun α => Real.exp (twist a (leafField τ α) σ)) τ.1.toMeasure ∧
    0 < extra a τ σ) ∧
  (∀ (K : Mat d L) (a : Vec d L) (B : Finset (Torus d L)),
    Measurable ((auxSpin p K a).conditionPlus B) ∧
    ∀ ω, 0 < ((auxSpin p K a).realized ω).toMeasure.real (pinEvent B)) ∧
  (∀ n (F : Test d L), First n F →
    expect p .original ∅ F = average (finite p d L) F) ∧
  (∀ (i : System) (B : Finset (Torus d L)) n (F : Test d L), First n F →
    ∀ π : Equiv.Perm (Torus d L), (∀ x y, torusDist (π x) (π y) = torusDist x y) →
      expect p i (B.image π) (fun σ => F (fun a => σ a ∘ π)) = expect p i B F)

def spectralFacts (p : Parameters) (d : Dim) (L : Side) (i : System) : Prop :=
  g p d L i = 2 * ∑ k ∈ highModes d L, (1 - lam k) * density p i k ∧
  (∀ (s : Torus d L) (a b : ℕ), a ≠ b →
    normSq p i (highField s a b) ≤ lengthSq s * g p d L i ∧
    normSq p i (raw s a b) ≤ 4 * eta d ^ 2 + lengthSq s * g p d L i) ∧
  ∀ s : Torus d L, RowBound
    (mul (high d L) (fun x y => torusK d L x y - torusK d L (x+s) y))
    (2 * Real.sqrt (rho d L))

def scoreFacts (p : Parameters) (C : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L), s ≠ 0 →
    (∀ (n : ℕ) (U : Test d L), 1 ≤ n → First n U →
      let D := fun θ => p.t * along p i B x s (fun σ => U σ * score n x s σ) θ
      ContinuousOn D (Icc 0 1) ∧
      (∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (along p i B x s U) (D θ) (Icc 0 1) θ) ∧
      along p i B x s U 0 = expect p i B U ∧
      (x ∉ B → x+s ∉ B → along p i B x s U 1 = expect p i B (swapTest x (x+s) U))) ∧
    (∀ (U : Test d L), First 2 U → (∀ σ, 0 ≤ U σ) →
      ∀ θ ∈ Icc (0:ℝ) 1, along p i B x s U θ ≤ C * expect p i B U)

end Parisi.Spatial
