module
public import Parisi.Branch.Statements.Product
public import Parisi.Core.Interface
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts
namespace Branch

structure Setup (n : ℕ) where
  p : Parameters
  C : Radius
  F : Test n
  ω : ℝ
  L : ℝ
  hn : 2 ≤ n
  hL : 0 ≤ L
  hF : lip L F

structure Site (n : ℕ) where
  d : Setup n
  D : System
  i : D.V
  rows : ∀ j, row D.K j ≤ d.C.val

variable {n : ℕ}

def Setup.A (d : Setup n) : ℝ :=
  |d.F 0| + d.L * Real.sqrt (Fintype.card (Pairs n) * d.C.val ^ 2)

def Setup.B (d : Setup n) : ℝ := 2 * d.A + 1

def Setup.W (d : Setup n) : ℝ := 1 + Real.exp (8 * d.p.t * d.C.val)

def Setup.J (d : Setup n) : ℝ := 2 * d.B * n * d.W

def Setup.K (d : Setup n) : ℝ := d.B * errorFactor n * Real.exp (8*d.p.γ) * d.W

def bw {V : Type} [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (τ : Spin V) : ℝ :=
  Real.exp (H τ) / partition H

def pad {V : Type} (u : Fin n → Spin V) : ℕ → Spin V :=
  fun j => if h : j < n then u ⟨j,h⟩ else allPlus V

def prefixScalars {V : Type} [Fintype V] [DecidableEq V] (H : Spin V → ℝ)
    (k : ℕ) (f : (ℕ → Spin V) → ℂ) : Prop :=
  let μ := (replicas (boltzmann H)).toMeasure
  Integrable f μ ∧
  (∫ σ, f σ ∂μ) = cavg (mass (n := k) (bw H)) (fun u => f (pad u)) ∧
  (∫ σ, ‖f σ‖ ∂μ) = avg (mass (n := k) (bw H)) (fun u => ‖f (pad u)‖)

def isBlockTest {X Y : Type} (k : ℕ) (f : (ℕ → X) → Y) : Prop :=
  ∀ σ τ, (∀ j, j < k → σ j = τ j) → f σ = f τ

def prefixRule : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ)
    (k : ℕ) (f : (ℕ → Spin V) → ℂ), isBlockTest k f → prefixScalars H k f

namespace Site
variable (x : Site n)
abbrev X := Spin (Outside x.i)
abbrev A := Noise (Outside x.i)
abbrev G := Outside x.i → ℝ
abbrev μA := (iid (Features (Outside x.i))).toMeasure
abbrev μG := (iid (Outside x.i)).toMeasure

def center : ℝ := fullMean x.d.p x.D.K x.i x.d.F
def U (a : x.A) := profileEnergy x.d.p (cavityProfile x.D.K x.i) a
def Y (g : x.G) := incident x.d.p x.D.K x.i g
def plus (a : x.A) (g : x.G) := fun τ => x.U a τ + x.Y g τ
def w (a : x.A) (g : x.G) := bw (x.plus a g)
def M (g : x.G) (τ : x.X) : ℝ := Real.exp (-2*x.Y g τ)
def m (a : x.A) (g : x.G) := avg (x.w a g) (x.M g)
def outsideTest (τ : ℕ → x.X) : ℝ :=
  readOff x.d.F (weighted (fun j : Outside x.i => x.D.K x.i j.val) τ)
def fullTest (σ : ℕ → Spin x.D.V) : ℝ := readOff x.d.F (weighted (x.D.K x.i) σ)
def E (g : x.G) (u : Fin n → x.X) : ℂ :=
  (↑(x.outsideTest (pad u) - x.center) : ℂ) * phase x.d.ω (x.Y g (pad u 0))
def Q (a : x.A) (g : x.G) := response (x.w a g) (x.M g) (x.E g)
def c (a : x.A) (g : x.G) := coeff (x.w a g) (x.M g) (x.E g)
def term (b : Bool) (g : x.G) := branchTerm x.d.p x.D.K x.i x.d.F x.d.ω b g
abbrev samples (a : x.A) (g : x.G) := (replicas (tiltAt x.d.p x.D.K x.i a g)).toMeasure
def absMean (b : Bool) (a : x.A) (g : x.G) : ℝ :=
  ∫ τ, ‖x.term b g τ‖ ∂x.samples a g
def result (b : Bool) := coefficient x.d.p x.D.K x.i x.d.F x.d.ω b
def valid (b : Bool) := branchIntegrable x.d.p x.D.K x.i x.d.F x.d.ω b

def bounds : Prop :=
  0 ≤ x.d.B ∧ (∀ σ, |x.fullTest σ - x.center| ≤ x.d.B) ∧
    ∀ g u, ‖x.E g u‖ ≤ x.d.B

def finiteData : Prop :=
  ∀ a g, facts (x.w a g) (x.M g) n ∧ taylor (x.w a g) (x.M g) (x.E g) x.d.B

def linked : Prop :=
  ∀ (a : x.A) (g : x.G) (b : Bool),
    Integrable (x.term b g) (x.samples a g) ∧
    (∫ τ, x.term b g τ ∂x.samples a g) = x.c a g b ∧
    x.absMean b a g ≤ if b then 2*x.d.B*n*x.m a g else x.d.B
end Site
end Branch
open Branch

def BranchWeightStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ), prob (bw H)

def BranchCubeStatement : Prop :=
  ∀ (n : ℕ) (d : Setup n), 0 ≤ d.A ∧
    ∀ y : Pairs n → ℝ, (∀ j, |y j| ≤ d.C.val) → |d.F y| ≤ d.A

def BranchOverlapStatement : Prop :=
  ∀ (n : ℕ) (x : Site n),
    (∀ y : Pairs n → ℝ, (∀ j, |y j| ≤ x.d.C.val) → |x.d.F y| ≤ x.d.A) →
    (∀ σ, |x.fullTest σ| ≤ x.d.A) ∧ (∀ τ, |x.outsideTest τ| ≤ x.d.A)

def BranchCenterStatement : Prop :=
  ReplicasStatement → SpinKernelStatement →
  ∀ (n : ℕ) (x : Site n), (∀ σ, |x.fullTest σ| ≤ x.d.A) →
    (∀ G : Law (Spin x.D.V), Integrable x.fullTest (replicas G).toMeasure) ∧
    Integrable (fun G => ∫ σ, x.fullTest σ ∂(replicas G).toMeasure)
      (profileEnsemble x.d.p x.D.K).toMeasure ∧ |x.center| ≤ x.d.A

def BranchBoundStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), 0 ≤ x.d.A →
    (∀ σ, |x.fullTest σ| ≤ x.d.A) → (∀ τ, |x.outsideTest τ| ≤ x.d.A) →
    |x.center| ≤ x.d.A → x.bounds

def BranchBoundsStatement : Prop := ∀ (n : ℕ) (x : Site n), x.bounds

def BranchFiniteStatement : Prop := ∀ (n : ℕ) (x : Site n), x.finiteData

def BranchAtomsStatement : Prop :=
  SpinKernelStatement → ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ)
    (k : ℕ) (u : Fin k → Spin V),
    (Measure.pi (fun _ : Fin k => (boltzmann H).toMeasure)).real {u} = mass (bw H) u

def BranchPrefixStatement : Prop :=
  ReplicasStatement → ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ)
    (k : ℕ) (f : (ℕ → Spin V) → ℂ), isBlockTest k f →
    (∀ u : Fin k → Spin V,
      (Measure.pi (fun _ : Fin k => (boltzmann H).toMeasure)).real {u} = mass (bw H) u) →
    prefixScalars H k f

def BranchPrefixRuleStatement : Prop := prefixRule

end Parisi
