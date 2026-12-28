module
public import Parisi.FiniteRecursion.Statements.Mark
public import Parisi.FiniteRecursion.Statements.Rows

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

variable {r : ℕ}

def shifted (p : Parameters) (q : Grid r) (h x : ℝ) : ℝ :=
  h + Real.sqrt (rootVar p q) * x

def rootPay (p : Parameters) (m : Fin r → ℝ) (q : Grid r) (h x : ℝ) : ℝ :=
  recursion m (gaps p q) (shifted p q h x) + lastVar p q / 2

def obsLog (p : Parameters) (q : Grid r) (h : ℝ) (D : Env r) : ℝ :=
  Real.log (coshMean h (oneDraw p q D))

def noiseMean (p : Parameters) (q : Grid r) (D : Env r) (c : ℝ) : ℝ :=
  ∫ y, Real.exp (c * y) ∂(oneDraw p q D).toMeasure

def TwoSignsStatement : Prop :=
  ∀ (ν : Law ℝ) (h : ℝ),
    Integrable (fun y => Real.exp ((1 : ℝ) * y)) ν.toMeasure →
    Integrable (fun y => Real.exp ((-1 : ℝ) * y)) ν.toMeasure →
    coshMean h ν =
      Real.exp h * (∫ y, Real.exp ((1 : ℝ) * y) ∂ν.toMeasure) +
      Real.exp (-h) * (∫ y, Real.exp ((-1 : ℝ) * y) ∂ν.toMeasure)

def MassSplitStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℝ) (u : ℝ) (wz : Tree r),
    GoodTilt d 1 wz → GoodTilt d (-1) wz →
    coshMass d u wz = Real.exp u * mass d 1 wz + Real.exp (-u) * mass d (-1) wz

def NoiseMomentStatement : Prop :=
  ObservationMeasurableStatement → NormalMomentStatement → GapFactsStatement →
  ∀ (p : Parameters) (r : ℕ) (q : Grid r), StrictMono q →
  ∀ (D : Env r) (c : ℝ), GoodTilt (gaps p q) c D.2 →
    Integrable (fun y => Real.exp (c * y)) (oneDraw p q D).toMeasure ∧
    noiseMean p q D c =
      Real.exp (c * (Real.sqrt (rootVar p q) * D.1) + c ^ 2 * lastVar p q / 2) *
        mass (gaps p q) c D.2

def LogAtStatement : Prop :=
  TwoSignsStatement → MassSplitStatement →
  ∀ (p : Parameters) (r : ℕ) (q : Grid r) (h x : ℝ) (wz : Tree r),
    (∀ c ∈ ({1, -1} : Set ℝ), GoodTilt (gaps p q) c wz ∧
      Integrable (fun y => Real.exp (c * y)) (oneDraw p q (x,wz)).toMeasure ∧
      noiseMean p q (x,wz) c =
        Real.exp (c * (Real.sqrt (rootVar p q) * x) + c ^ 2 * lastVar p q / 2) *
          mass (gaps p q) c wz) →
    obsLog p q h (x,wz) = logMass (gaps p q) (shifted p q h x) wz + lastVar p q / 2

def RootValueStatement : Prop :=
  ∀ (p : Parameters) (r : ℕ) (m : Fin r → ℝ) (q : Grid r),
    ValidLevels m → StrictMono q → ∀ h x,
    (∫ wz, obsLog p q h (x,wz) ∂tree m) = rootPay p m q h x

def RootAverageStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
  ∀ h, Integrable (rootPay p (levels ν q) q h) normal.toMeasure ∧
    cavityI p (rpc ν) h = ∫ x, rootPay p (levels ν q) q h x ∂normal.toMeasure

def RootIntegralStatement : Prop :=
  RootValueStatement →
  ∀ (p : Parameters) (r : ℕ) (m : Fin r → ℝ) (q : Grid r),
    ValidLevels m → StrictMono q → Measurable (oneDraw p q) → ∀ h,
    Integrable (fun ν => Real.log (coshMean h ν)) (mixture p m q).toMeasure →
    Integrable (rootPay p m q h) normal.toMeasure ∧
    (∫ ν, Real.log (coshMean h ν) ∂(mixture p m q).toMeasure) =
      ∫ x, rootPay p m q h x ∂normal.toMeasure

end Parisi.FiniteRecursion
