module
public import Parisi.Branch.Statements.Site

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts
namespace Branch

def lap {X : Type} [Fintype X] (w Y : X → ℝ) (r : ℝ) : ℝ :=
  avg w (fun τ => Real.exp (r * Y τ))

namespace Site
variable {n : ℕ} (x : Site n)

def major (a : x.A) (g : x.G) := 1 + lap (bw (x.U a)) (x.Y g) (-4)

def fieldVar : ℝ := x.d.p.t * row x.D.K x.i

def incidentMoments : Prop :=
  ∀ τ : x.X, Integrable (fun g => Real.exp (-4 * x.Y g τ)) x.μG ∧
    (∫ g, Real.exp (-4 * x.Y g τ) ∂x.μG) = Real.exp (8 * x.fieldVar)

def moments : Prop :=
  (∀ a g, 1 ≤ x.major a g ∧ x.m a g ≤ x.major a g ∧ x.m a g ^ 2 ≤ x.major a g) ∧
  (∀ a, Integrable (x.major a) x.μG ∧ (∫ g, x.major a g ∂x.μG) ≤ x.d.W)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def iter (f : x.A → x.G → Z) : Z := ∫ a, ∫ g, f a g ∂x.μG ∂x.μA

def sections (f : x.A → x.G → Z) : Prop :=
  (∀ a, Integrable (f a) x.μG) ∧ Integrable (fun a => ∫ g, f a g ∂x.μG) x.μA

def control : Prop :=
  (∀ b, x.valid b ∧ x.sections (fun a g => x.c a g b) ∧
    x.result b = x.iter (fun a g => x.c a g b)) ∧ ‖x.result true‖ ≤ x.d.J

end Site
end Branch
open Branch

def BranchReciprocalStatement : Prop :=
  ∀ (X : Type) [Fintype X] (w Y : X → ℝ), prob w →
    1 ≤ lap w Y 1 * lap w Y (-1)

def BranchSquaresStatement : Prop :=
  ∀ (X : Type) [Fintype X] (w Y : X → ℝ), prob w →
    lap w Y (-1) ^ 4 ≤ lap w Y (-4)

def BranchRatioStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H Y : Spin V → ℝ),
    0 < lap (bw H) Y 1 ∧
    avg (bw (fun σ => H σ + Y σ)) (fun σ => Real.exp (-2*Y σ)) =
      lap (bw H) Y (-1) / lap (bw H) Y 1

def BranchMajorStatement : Prop :=
  ∀ (u v r m : ℝ), 0 < u → 1 ≤ u*v → v^4 ≤ r → m = v/u →
    1 ≤ 1+r ∧ m ≤ 1+r ∧ m^2 ≤ 1+r

def BranchPointMajorStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (a : x.A) (g : x.G),
    1 ≤ x.major a g ∧ x.m a g ≤ x.major a g ∧ x.m a g ^ 2 ≤ x.major a g

def BranchVarianceStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (τ : x.X),
    ∃ v : x.G, (∀ g, x.Y g τ = lin v g) ∧ sqNorm v = x.fieldVar

def BranchLinearMomentStatement : Prop :=
  GaussianStatement → ∀ (I : Type) [Fintype I] (v : I → ℝ),
    Integrable (fun g => Real.exp (-4 * lin v g)) (iid I).toMeasure ∧
    (∫ g, Real.exp (-4 * lin v g) ∂(iid I).toMeasure) = Real.exp (8 * sqNorm v)

def BranchIncidentStatement : Prop := ∀ (n : ℕ) (x : Site n), x.incidentMoments

def BranchMixtureStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.incidentMoments →
    ∀ a : x.A, prob (bw (x.U a)) →
      Integrable (x.major a) x.μG ∧ (∫ g, x.major a g ∂x.μG) ≤ x.d.W

def BranchMomentStatement : Prop := ∀ (n : ℕ) (x : Site n), x.moments

def BranchSectionStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.moments →
    ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (f : x.A → x.G → Z) (K : ℝ), 0 ≤ K → StronglyMeasurable (Function.uncurry f) →
      (∀ a g, ‖f a g‖ ≤ K * x.major a g) →
      ∀ a, Integrable (f a) x.μG ∧ ‖∫ g, f a g ∂x.μG‖ ≤ K * x.d.W

def BranchOuterStatement : Prop :=
  ∀ (n : ℕ) (x : Site n)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (f : x.A → x.G → Z) (C : ℝ), StronglyMeasurable (Function.uncurry f) →
    (∀ a, Integrable (f a) x.μG ∧ ‖∫ g, f a g ∂x.μG‖ ≤ C) →
    x.sections f ∧ ‖x.iter f‖ ≤ C

def BranchDomStatement : Prop :=
  ∀ (n : ℕ) (x : Site n)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (f : x.A → x.G → Z) (K : ℝ), 0 ≤ K → StronglyMeasurable (Function.uncurry f) →
      (∀ a g, ‖f a g‖ ≤ K * x.major a g) →
      x.sections f ∧ ‖x.iter f‖ ≤ K * x.d.W

def BranchMeasuredStatement : Prop :=
  ∀ (n : ℕ) (x : Site n),
    (∀ τ, Measurable (fun g => x.Y g τ)) ∧
    (∀ τ, Measurable (fun p : x.A × x.G => x.w p.1 p.2 τ)) ∧
    (∀ u, Measurable (fun g => x.E g u))

def BranchCoeffMeasStatement : Prop :=
  ∀ (n : ℕ) (x : Site n),
    (∀ τ, Measurable (fun g => x.Y g τ)) →
    (∀ τ, Measurable (fun p : x.A × x.G => x.w p.1 p.2 τ)) →
    (∀ u, Measurable (fun g => x.E g u)) →
    ∀ b, StronglyMeasurable (fun p : x.A × x.G => x.c p.1 p.2 b)

def BranchNormMeasStatement : Prop :=
  ∀ (n : ℕ) (x : Site n),
    (∀ τ, Measurable (fun g => x.Y g τ)) →
    (∀ τ, Measurable (fun p : x.A × x.G => x.w p.1 p.2 τ)) →
    ∀ b, (∀ g, isBlockTest (n+1) (x.term b g)) →
    (∀ a g, prefixScalars (x.plus a g) (n+1) (x.term b g)) →
    StronglyMeasurable (Function.uncurry (x.absMean b))

def BranchSizesStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.bounds → x.linked → x.moments →
    ∀ b a g, ‖x.absMean b a g‖ ≤ 2*x.d.B*n*x.major a g ∧
      ‖x.c a g b‖ ≤ 2*x.d.B*n*x.major a g

def BranchControlStatement : Prop := ∀ (n : ℕ) (x : Site n), x.control

end Parisi
