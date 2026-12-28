module
public import Parisi.Branch.Statements.Moment

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local
namespace Branch

def gauss (p : Parameters) := gaussianReal 0 p.γ.toNNReal

def arg (ε h : ℝ) : ℝ := ε * Real.exp (-2*h)

def linFactor (p : Parameters) (ε : ℝ) : ℝ := ε * Real.exp (2*p.γ)

def quadFactor (p : Parameters) (ε : ℝ) : ℝ := ε^2 * Real.exp (8*p.γ)

def fieldMoments (p : Parameters) (ε : ℝ) : Prop :=
  Integrable (arg ε) (gauss p) ∧ (∫ h, arg ε h ∂gauss p) = linFactor p ε ∧
  Integrable (fun h => arg ε h ^ 2) (gauss p) ∧
    (∫ h, arg ε h ^ 2 ∂gauss p) = quadFactor p ε

namespace Site
variable {n : ℕ} (x : Site n)

def atTilt (ε : ℝ) (a : x.A) (g : x.G) : ℂ :=
  ∫ h, x.Q a g (arg ε h) ∂gauss x.d.p

def shifted (ε : ℝ) : ℂ := x.iter (x.atTilt ε)

def regularQ : Prop :=
  Measurable (fun v : (x.A × x.G) × ℝ => x.Q v.1.1 v.1.2 v.2) ∧
    (∀ a g, Measurable (x.Q a g)) ∧ ∀ a g s, 0 ≤ s → ‖x.Q a g s‖ ≤ x.d.B

def goodField (f : x.A → x.G → ℝ → ℂ) : Prop :=
  (∀ a g, Integrable (f a g) (gauss x.d.p)) ∧
    x.sections (fun a g => ∫ h, f a g h ∂gauss x.d.p)

def expanded (ε : ℝ) : Prop :=
  ‖x.shifted ε - x.result false - (linFactor x.d.p ε : ℂ) * x.result true‖ ≤
    x.d.K * ε^2

def localError (ε : ℝ) : Prop :=
  ∀ a g, ‖x.atTilt ε a g - x.c a g false -
      (linFactor x.d.p ε : ℂ) * x.c a g true‖ ≤
    (x.d.B * errorFactor n * quadFactor x.d.p ε) * x.major a g

end Site
end Branch
open Branch

def BranchFieldMomentsStatement : Prop :=
  ∀ (p : Parameters) (ε : ℝ), fieldMoments p ε

def BranchQMeasStatement : Prop :=
  ∀ (n : ℕ) (x : Site n),
    (∀ τ, Measurable (fun g => x.Y g τ)) →
    (∀ τ, Measurable (fun p : x.A × x.G => x.w p.1 p.2 τ)) →
    (∀ u, Measurable (fun g => x.E g u)) →
    Measurable (fun v : (x.A × x.G) × ℝ => x.Q v.1.1 v.1.2 v.2) ∧
    (∀ a g, Measurable (x.Q a g)) ∧
    ∀ ε : ℝ, Measurable (fun v : (x.A × x.G) × ℝ => x.Q v.1.1 v.1.2 (arg ε v.2))

def BranchRegularStatement : Prop := ∀ (n : ℕ) (x : Site n), x.regularQ

def BranchFieldSectionsStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (f : x.A → x.G → ℝ → ℂ) (B : ℝ),
    Measurable (fun v : (x.A × x.G) × ℝ => f v.1.1 v.1.2 v.2) →
    (∀ a g h, ‖f a g h‖ ≤ B) → x.goodField f

def BranchTiltSectionsStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (ε : ℝ), 0 < ε →
    x.goodField (fun a g h => x.Q a g (arg ε h))

def BranchScalarErrorStatement : Prop :=
  ∀ (p : Parameters) (ε : ℝ) (f : ℝ → ℂ) (A D : ℂ) (K : ℝ),
    fieldMoments p ε → Integrable f (gauss p) →
    (∀ h, ‖f h - A - (arg ε h : ℂ) * D‖ ≤ K * arg ε h ^ 2) →
    ‖(∫ h, f h ∂gauss p) - A - (linFactor p ε : ℂ) * D‖ ≤ K * quadFactor p ε

def BranchScaleErrorStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.bounds → x.moments → x.finiteData →
    ∀ ε : ℝ, 0 < ε → ∀ a g h,
      ‖x.Q a g (arg ε h) - x.c a g false - (arg ε h : ℂ) * x.c a g true‖ ≤
        (x.d.B * errorFactor n * x.major a g) * arg ε h ^ 2

def BranchLocalErrorStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (ε : ℝ), 0 < ε → x.localError ε

def BranchIterLinearStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (f u v : x.A → x.G → ℂ) (z : ℂ),
    x.sections f → x.sections u → x.sections v →
    let r := fun a g => f a g - u a g - z * v a g
    x.sections r ∧ x.iter r = x.iter f - x.iter u - z * x.iter v

def BranchIterBoundStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (r : x.A → x.G → ℂ) (K : ℝ), x.moments → x.sections r →
    0 ≤ K → (∀ a g, ‖r a g‖ ≤ K * x.major a g) → ‖x.iter r‖ ≤ K * x.d.W

def BranchConstantsStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.bounds →
    0 ≤ x.d.J ∧ 0 ≤ x.d.K ∧
    ∀ ε : ℝ, 0 ≤ x.d.B * errorFactor n * quadFactor x.d.p ε ∧
      x.d.B * errorFactor n * quadFactor x.d.p ε * x.d.W = x.d.K * ε^2

def BranchExpansionStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), 0 ≤ x.d.J ∧ 0 ≤ x.d.K ∧ ‖x.result true‖ ≤ x.d.J ∧
    ∀ ε : ℝ, 0 < ε → x.expanded ε

end Parisi
