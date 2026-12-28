module
public import Parisi.Branch.Statements.Flip

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local
namespace Branch

def shift (ε : ℝ) : ℝ := -(Real.log ε) / 2
def rn (p : Parameters) (a h : ℝ) := Real.exp ((a*h-a^2/2)/p.γ)
def cap (p : Parameters) (a R h : ℝ) := R * rn p a h / (R + rn p a h)
def cost (p : Parameters) (a B : ℝ) := B * Real.exp (a^2 / p.γ)
def lipPair (φ : ℝ → ℝ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ a b c d, ‖φ a b - φ c d‖ ^ 2 ≤ M^2 * ((a-c)^2+(b-d)^2)
def cm (p : Parameters) (a : ℝ) (f : ℝ → ℂ) : Prop :=
  Integrable (fun h => (rn p a h : ℂ) * f h) (gauss p) ∧
    (∫ h, (rn p a h : ℂ) * f h ∂gauss p) = ∫ h, f (h+a) ∂gauss p

namespace Site
variable {n : ℕ} (x : Site n)
def compare (ε R : ℝ) : Prop :=
  ‖x.shifted ε‖ ≤ ‖x.cov (cap x.d.p (shift ε) R)‖ / 2 +
    cost x.d.p (shift ε) x.d.B / R
end Site
end Branch
open Branch

def BranchCapStatement : Prop :=
  ∀ (p : Parameters) (a R : ℝ), 0 < R →
    bounded (cap p a R) R ∧ ∀ h, |rn p a h - cap p a R h| ≤ (rn p a h)^2 / R

def BranchCapLipStatement : Prop :=
  ∀ (p : Parameters) (a R : ℝ), 0 < R → ∀ h k,
    |cap p a R h - cap p a R k| ≤ R * |a/p.γ| * |h-k|

def BranchPhaseStatement : Prop :=
  ∀ ω u v, ‖phase ω u - phase ω v‖ ≤ |ω| * |u-v|

def BranchWaveStatement : Prop :=
  ∀ (k : ℝ → ℝ) (R L ω : ℝ), bounded k R → 0 ≤ L →
    (∀ h j, |k h - k j| ≤ L * |h-j|) →
    (∀ u v, ‖phase ω u - phase ω v‖ ≤ |ω| * |u-v|) →
    lipPair (wave k ω)

def BranchLipschitzStatement : Prop :=
  ∀ (p : Parameters) (a R ω : ℝ), 0 < R → lipPair (wave (cap p a R) ω)

def BranchLikelihoodStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), Integrable (rn p a) (gauss p) ∧
    Integrable (fun h => (rn p a h)^2) (gauss p) ∧
    (∫ h, (rn p a h)^2 ∂gauss p) = Real.exp (a^2/p.γ)

def BranchSquareStatement : Prop :=
  ∀ (p : Parameters) (a h : ℝ),
    gaussianPDFReal 0 p.γ.toNNReal h * rn p a h = gaussianPDFReal a p.γ.toNNReal h

def BranchTranslationStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), Integrable (rn p a) (gauss p) →
    (∀ h, gaussianPDFReal 0 p.γ.toNNReal h * rn p a h = gaussianPDFReal a p.γ.toNNReal h) →
    ∀ (f : ℝ → ℂ) (B : ℝ), Measurable f → (∀ h, ‖f h‖ ≤ B) → cm p a f

def BranchShiftStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (f : ℝ → ℂ) (B : ℝ),
    Measurable f → (∀ h, ‖f h‖ ≤ B) → cm p a f

def BranchCapErrorStatement : Prop :=
  ∀ (p : Parameters) (a R : ℝ) (f : ℝ → ℂ) (B : ℝ), 0 < R →
    (∀ h, ‖f h‖ ≤ B) → cm p a f →
    Integrable (fun h => (cap p a R h : ℂ) * f h) (gauss p) →
    (∀ h, |rn p a h - cap p a R h| ≤ (rn p a h)^2 / R) →
    Integrable (fun h => (rn p a h)^2) (gauss p) →
    (∫ h, (rn p a h)^2 ∂gauss p) = Real.exp (a^2/p.γ) →
    ‖(∫ h, f (h+a) ∂gauss p) - (∫ h, (cap p a R h : ℂ) * f h ∂gauss p)‖ ≤
      cost p a B / R

def BranchArgumentStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ h : ℝ, Real.exp (-2*(h+shift ε)) = arg ε h

def BranchPointShiftStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (ε R : ℝ), 0 < ε → 0 < R → ∀ a g,
    ‖x.atTilt ε a g - x.capped (cap x.d.p (shift ε) R) a g‖ ≤
      cost x.d.p (shift ε) x.d.B / R

def BranchIterDiffStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (f u : x.A → x.G → ℂ) (C : ℝ),
    x.sections f → x.sections u → (∀ a g, ‖f a g - u a g‖ ≤ C) →
    ‖x.iter f - x.iter u‖ ≤ C

def BranchCompareStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (ε R : ℝ), 0 < ε → 0 < R → x.compare ε R

end Parisi
