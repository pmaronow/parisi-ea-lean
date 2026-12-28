module
public import Parisi.FiniteRecursion.Statements.Evaluation
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

variable {r : ℕ}

def scaleError (d : Fin r → ℝ) (u : ℝ) := Real.exp (-2*u + 2 * ∑ i, d i)

def PathLawStatement : Prop :=
  ∀ (r : ℕ) (α : Branches r), Measurable (pathMarks (T := ℝ) α) ∧
    (markLaw (normals r)).toMeasure.map (pathMarks α) = (iid (Fin r)).toMeasure

def PathMomentStatement : Prop :=
  GaussianStatement → PathLawStatement →
  ∀ (r : ℕ) (d : Fin r → ℝ), (∀ i, 0 ≤ d i) → ∀ α : Branches r,
    Integrable (fun z => Real.exp (tilt d (-2) (pathMarks α z)))
      (markLaw (normals r)).toMeasure ∧
    (∫ z, Real.exp (tilt d (-2) (pathMarks α z)) ∂(markLaw (normals r)).toMeasure) =
      Real.exp (2 * ∑ i, d i)

def FixedWeightStatement : Prop :=
  GaussianStatement → PathLawStatement → PathMomentStatement →
  ∀ (r : ℕ) (d : Fin r → ℝ), (∀ i, 0 ≤ d i) → ∀ w : Law (Branches r),
    (∫ z, mass d (-2) (w,z) ∂(markLaw (normals r)).toMeasure) =
      Real.exp (2 * ∑ i, d i)

def TreeMomentStatement : Prop :=
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → (∀ i, 0 ≤ d i) →
    Integrable (mass d (-2)) (tree m) ∧
    (∫ wz, mass d (-2) wz ∂tree m) = Real.exp (2 * ∑ i, d i)

def ReciprocalStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℝ) (wz : Tree r),
    GoodTilt d 1 wz → GoodTilt d (-1) wz → 1 ≤ mass d 1 wz * mass d (-1) wz

def SecondMomentStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℝ) (wz : Tree r),
    GoodTilt d (-1) wz → GoodTilt d (-2) wz → mass d (-1) wz ^ 2 ≤ mass d (-2) wz

def RatioBoundStatement : Prop :=
  ∀ u A B C : ℝ, 0 < A → 0 < B → 1 ≤ A * B → B ^ 2 ≤ C →
    Real.log (Real.exp u * A + Real.exp (-u) * B) - u - Real.log A ∈
      Icc 0 (Real.exp (-2*u) * C)

def PointTailStatement : Prop :=
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → ∀ u : ℝ,
    ∀ᵐ wz ∂tree m, logMass d u wz - u - Real.log (mass d 1 wz) ∈
      Icc 0 (Real.exp (-2*u) * mass d (-2) wz)

def AverageBoundsStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f g k : X → ℝ) (a : ℝ), Integrable f μ → Integrable g μ → Integrable k μ →
    (∀ᵐ x ∂μ, f x - g x - a ∈ Icc 0 (k x)) →
    (∫ x, f x ∂μ) - (∫ x, g x ∂μ) - a ∈ Icc 0 (∫ x, k x ∂μ)

def InnerTailStatement : Prop :=
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → (∀ i, 0 ≤ d i) → ∀ u : ℝ,
    recursion m d u - u - drift m d ∈ Icc 0 (scaleError d u)

def GapIndicatorStatement : Prop :=
  ∀ (r : ℕ) (q : Grid r), StrictMono q → ∀ j : Fin (r+1),
    (∑ i : Fin r, (Iic (q i.castSucc)).indicator
      (fun _ => (q i.succ).val - (q i.castSucc).val) (q j)) =
        (q (Fin.last r)).val - (q j).val

def FirstMomentStatement : Prop :=
  GapIndicatorStatement →
  ∀ (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
    (∑ i, levels ν q i * ((q i.succ).val - (q i.castSucc).val)) =
      (q (Fin.last r)).val - moment ν 1

def DriftStatement : Prop :=
  GapIndicatorStatement → FirstMomentStatement →
  ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
    drift (levels ν q) (gaps p q) + lastVar p q / 2 = p.t / 2 * (1 - moment ν 1)

def RootLinearStatement : Prop :=
  ∀ (p : Parameters) (r : ℕ) (q : Grid r) (h : ℝ),
    Integrable (shifted p q h) normal.toMeasure ∧
    (∫ x, shifted p q h x ∂normal.toMeasure) = h

def RootExpStatement : Prop :=
  NormalMomentStatement → GapFactsStatement →
  ∀ (p : Parameters) (r : ℕ) (q : Grid r), StrictMono q → ∀ h : ℝ,
    Integrable (fun x => scaleError (gaps p q) (shifted p q h x)) normal.toMeasure ∧
    (∫ x, scaleError (gaps p q) (shifted p q h x) ∂normal.toMeasure) ≤
      Real.exp (2*p.t - 2*h)

def AtomicTailStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
    ∀ h : ℝ, cavityI p (rpc ν) h - h - p.t / 2 * (1 - moment ν 1) ∈
      Icc 0 (Real.exp (2*p.t - 2*h))

end Parisi.FiniteRecursion
