module
public import Parisi.Branch.Statements.Density

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts
namespace Branch

def wave (k : ℝ → ℝ) (ω h y : ℝ) : ℂ := (k h : ℂ) * phase ω y

def bounded (k : ℝ → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ Measurable k ∧ ∀ h, |k h| ≤ R

namespace Site
variable {n : ℕ} (x : Site n)

def flip : Spin x.D.V := fun j => if j = x.i then false else true
def turn (z : x.Z) : x.Z := gaugeNoise x.flip z
def changeSpin (σ : Spin x.D.V) := spinProduct x.flip σ
def changeTuple (u : Fin n → Spin x.D.V) := fun j => x.changeSpin (u j)
def test (k : ℝ → ℝ) (z : x.Z) := factorTerm x.d.p x.D.K x.i x.d.F (wave k x.d.ω) z
def cov (k : ℝ → ℝ) := factorCov x.d.p x.D.K x.i x.d.F (wave k x.d.ω)
def posPart (k : ℝ → ℝ) (z : x.Z) (u : Fin n → Spin x.D.V) : ℂ :=
  if pad u 0 x.i then x.test k z (pad u) else 0
def splitTest (k : ℝ → ℝ) (v : x.A × x.G × ℝ) : ℂ :=
  (k v.2.2 : ℂ) * x.Q v.1 v.2.1 (Real.exp (-2*v.2.2))
def capped (k : ℝ → ℝ) (a : x.A) (g : x.G) : ℂ :=
  ∫ h, (k h : ℂ) * x.Q a g (Real.exp (-2*h)) ∂gauss x.d.p

def flipLaw : Prop :=
  Function.Bijective x.changeTuple ∧ MeasurePreserving x.turn x.μZ x.μZ ∧
  ∀ z u, mass (bw (x.energy (x.turn z))) (x.changeTuple u) = mass (bw (x.energy z)) u

def flipped : Prop :=
  ∀ k z u, x.test k z (pad u) =
    x.posPart k z u + x.posPart k (x.turn z) (x.changeTuple u)

def posLaw : Prop :=
  ∀ k z, cavg (mass (bw (x.energy z))) (x.posPart k z) = x.splitTest k (x.parts z)

def covLaw : Prop :=
  ∀ k z, (∫ σ, x.test k z σ ∂(replicas ((profileKernel x.d.p x.D.K).realized z)).toMeasure) =
    x.splitTest k (x.parts z) + x.splitTest k (x.parts (x.turn z))

def reduction : Prop :=
  ∀ (k : ℝ → ℝ) (R : ℝ), bounded k R →
    x.sections (x.capped k) ∧ x.cov k = 2 * x.iter (x.capped k)
end Site
end Branch
open Branch

def BranchFlipLawStatement : Prop :=
  GaugeStatement → ∀ (n : ℕ) (x : Site n), x.flipLaw

def BranchFlipSignsStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), (∀ σ, dropSite x.i (x.changeSpin σ) = dropSite x.i σ ∧
      x.changeSpin σ x.i = !(σ x.i)) ∧
    ∀ z, x.H (x.turn z) = -x.H z ∧ (x.parts (x.turn z)).2.1 = -(x.parts z).2.1

def BranchFlipTestStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.agrees →
    (∀ σ, dropSite x.i (x.changeSpin σ) = dropSite x.i σ ∧ x.changeSpin σ x.i = !(σ x.i)) →
    (∀ z, x.H (x.turn z) = -x.H z ∧ (x.parts (x.turn z)).2.1 = -(x.parts z).2.1) →
    x.flipped

def BranchPositiveStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.agrees →
    ∀ (k : ℝ → ℝ) (z : x.Z) (u : Fin n → Spin x.D.V),
    x.posPart k z u = (k (x.H z) : ℂ) *
      (if pad u 0 x.i then x.E (x.parts z).2.1 (fun j => dropSite x.i (u j)) else 0)

def BranchPosLawStatement : Prop := ∀ (n : ℕ) (x : Site n), x.posLaw

def BranchTestCylinderStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), isBlockTest n x.fullTest → ∀ k z, isBlockTest n (x.test k z)

def BranchRelabelStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.flipLaw → x.flipped → x.posLaw →
    ∀ k z, cavg (mass (n := n) (bw (x.energy z))) (fun u => x.test k z (pad u)) =
      x.splitTest k (x.parts z) + x.splitTest k (x.parts (x.turn z))

def BranchCovLawStatement : Prop := ∀ (n : ℕ) (x : Site n), x.flipLaw ∧ x.covLaw

def BranchPieceStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.regularQ →
    ∀ (k : ℝ → ℝ) (R : ℝ), bounded k R →
      Measurable (x.splitTest k) ∧ ∀ z, ‖x.splitTest k z‖ ≤ R * x.d.B

def BranchDoubleStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.flipLaw → x.covLaw →
    ∀ k, Measurable (x.splitTest k) → x.splitLaw →
    Integrable (fun z => x.splitTest k (x.parts z)) x.μZ →
    x.cov k = 2 * ∫ z, x.splitTest k (x.parts z) ∂x.μZ

def BranchReductionStatement : Prop := ∀ (n : ℕ) (x : Site n), x.reduction

end Parisi
