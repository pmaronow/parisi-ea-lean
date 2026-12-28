module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

def plGramStatement : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (A : K → I → ℝ) (B : K → J → ℝ), (∀ i j, lin (A i) (A j) = lin (B i) (B j)) →
    (iid I).toMeasure.map (fun z i => lin (A i) z) =
      (iid J).toMeasure.map (fun z i => lin (B i) z)

def plIidStatement : Prop :=
  ∀ (I : Type) [Fintype I], (iid I).toMeasure = Measure.pi fun _ : I => standard

def plAffine (a b h : ℝ) : ℝ :=
  a * Real.exp ((h ^ 2 - (a * h + b) ^ 2) / 2)

def plSite (g v h y : ℝ) : ℝ :=
  Real.sqrt (g / (g + v)) * Real.exp ((Real.sqrt g * h) ^ 2 / (2*g) -
    (Real.sqrt g * h + y) ^ 2 / (2*(g+v)))

def plSlope (g v : ℝ) : ℝ := Real.sqrt g / Real.sqrt (g + v)
def plRadius (g v : ℝ) : ℝ := Real.sqrt (v / (g + v))
def plMoment (q r : ℝ) : ℝ :=
  Real.rpow (1 - r ^ 2) (q/2) / Real.sqrt (1 - q ^ 2 * r ^ 2)

def plDensityCancelStatement : Prop :=
  ∀ a b h : ℝ, gaussianPDFReal 0 1 h * plAffine a b h =
    a * gaussianPDFReal 0 1 (a * h + b)

def plAffineEvalStatement : Prop :=
  plDensityCancelStatement →
  ∀ a b : ℝ, 0 < a → ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    (∫ h, plAffine a b h * f (a * h + b) ∂standard) = ∫ h, f h ∂standard

def plAffineScalarStatement : Prop :=
  ∀ a b : ℝ, 0 < a → Integrable (plAffine a b) standard ∧
    ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ h, plAffine a b h * f (a * h + b) ∂standard) = ∫ h, f h ∂standard

def plSquareStatement : Prop :=
  ∀ c : ℝ, c < 1 →
    let f := fun h : ℝ => Real.exp (c * h ^ 2 / 2)
    Integrable f standard ∧ (∫ h, f h ∂standard) = (Real.sqrt (1 - c))⁻¹

def plGaussianSquareStatement : Prop := plAffineScalarStatement → plSquareStatement

def plScalesStatement : Prop :=
  ∀ g v : ℝ, 0 < g → 0 ≤ v →
    0 < plSlope g v ∧ 0 ≤ plRadius g v ∧ plRadius g v < 1 ∧
    plSlope g v ^ 2 + plRadius g v ^ 2 = 1 ∧
    plSlope g v ^ 2 = g / (g + v) ∧ plRadius g v ^ 2 = v / (g + v)

def plStandardizeStatement : Prop :=
  ∀ g v : ℝ, 0 < g → 0 ≤ v → ∀ h y : ℝ,
    plSite g v h y = plAffine (plSlope g v) (y / Real.sqrt (g + v)) h

def plCos (r : ℝ) := Real.sqrt ((1 + r) / 2)
def plSin (r : ℝ) := Real.sqrt ((1 - r) / 2)
def plRotate (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (plSin r * z.1 + plCos r * z.2, plCos r * z.1 - plSin r * z.2)

def plAxesStatement : Prop :=
  ∀ a r : ℝ, 0 < a → 0 ≤ r → r < 1 → a ^ 2 + r ^ 2 = 1 →
    plCos r ^ 2 + plSin r ^ 2 = 1 ∧ plCos r ^ 2 - plSin r ^ 2 = r ∧
    2 * plCos r * plSin r = a

def plOrthogonalStatement : Prop :=
  plGramStatement → plIidStatement → ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
    MeasurePreserving (fun z : ℝ × ℝ => (s * z.1 + c * z.2, c * z.1 - s * z.2))
      (standard.prod standard) (standard.prod standard)

def plDiagonalStatement : Prop :=
  ∀ a r c s : ℝ, c ^ 2 + s ^ 2 = 1 → c ^ 2 - s ^ 2 = r → 2 * c * s = a →
    ∀ h k : ℝ, h ^ 2 - (a * h + r * k) ^ 2 =
      r * ((c * h - s * k) ^ 2 - (s * h + c * k) ^ 2)

def plSeparated (q r : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.rpow (1 - r ^ 2) (q/2) *
    (Real.exp ((-(q*r)) * z.1 ^ 2 / 2) * Real.exp (q*r * z.2 ^ 2 / 2))

def plPowerIdentityStatement : Prop :=
  plDiagonalStatement → ∀ a r : ℝ, 0 < a → a ^ 2 + r ^ 2 = 1 →
    plCos r ^ 2 + plSin r ^ 2 = 1 → plCos r ^ 2 - plSin r ^ 2 = r →
    2 * plCos r * plSin r = a → ∀ (q : ℝ) (z : ℝ × ℝ),
    Real.rpow (plAffine a (r * z.2) z.1) q = plSeparated q r (plRotate r z)

def plSeparatedMomentStatement : Prop :=
  plSquareStatement →
  ∀ q r : ℝ, 0 < q → 0 ≤ r → q * r < 1 →
    Measurable (plSeparated q r) ∧ Integrable (plSeparated q r) (standard.prod standard) ∧
    (∫ z, plSeparated q r z ∂standard.prod standard) = plMoment q r

def plPairLinkStatement : Prop :=
  plStandardizeStatement → ∀ g v : ℝ, 0 < g → 0 ≤ v → ∀ h k : ℝ,
    plSite g v h (Real.sqrt v * k) = plAffine (plSlope g v) (plRadius g v * k) h

def plPairMomentStatement : Prop :=
  ∀ g v q : ℝ, 0 < g → 0 ≤ v → 0 < q → q * plRadius g v < 1 →
    let f := fun z : ℝ × ℝ => Real.rpow (plSite g v z.1 (Real.sqrt v * z.2)) q
    Integrable f (standard.prod standard) ∧
    (∫ z, f z ∂standard.prod standard) = plMoment q (plRadius g v)

end Parisi
