module
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Local Contracts

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

def psBase (w : S → ℝ) : Prop := (∀ h, 0 ≤ w h) ∧ 0 < ∑ h, w h

def psZ (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) : ℝ :=
  ∑ h, w h * Real.exp (lin (A h) z)

def psRaw (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (j : I) (l : ℕ) : ℝ :=
  ∑ h, w h * Real.exp (lin (A h) z) * A h j ^ l

def psMean (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (j : I) : ℝ :=
  psRaw A w z j 1 / psZ A w z

def psVar (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (j : I) : ℝ :=
  psRaw A w z j 2 / psZ A w z - psMean A w z j ^ 2

def psStep (z : I → ℝ) (j : I) (t : ℝ) : I → ℝ := z + t • Pi.single j 1

def psEnergy (M : Finset I) (u : I → ℝ) : ℝ := ∑ j ∈ M, u j ^ 2

def psStart (M : Finset I) (j : I) : ℝ := if j ∈ M then 0 else 1

structure PsBlock (I S : Type) where
  A : S → I → ℝ
  w : S → ℝ
  v : S → ℝ
  u : I → ℝ
  a : ℝ
  b : ℝ

def PsBlock.valid (P : PsBlock I S) : Prop := psBase P.w ∧ psBase P.v

def PsBlock.f (P : PsBlock I S) (z : I → ℝ) : ℝ :=
  Real.exp (lin P.u z + P.a * Real.log (psZ P.A P.w z) + P.b * Real.log (psZ P.A P.v z))

def PsBlock.g (P : PsBlock I S) (z : I → ℝ) (j : I) : ℝ :=
  P.u j + P.a * psMean P.A P.w z j + P.b * psMean P.A P.v z j

def PsBlock.h (P : PsBlock I S) (z : I → ℝ) (j : I) : ℝ :=
  P.a * psVar P.A P.w z j + P.b * psVar P.A P.v z j

def PsBlock.control (P : PsBlock I S) (M : Finset I) (T D : ℝ) : Prop :=
  1 ≤ T ∧ 0 ≤ D ∧ |P.a| + |P.b| ≤ 2*T ∧ psEnergy M P.u ≤ T^2 * D ∧
    ∀ h, psEnergy M (P.A h) ≤ D

def PsZPositiveStatement : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (A : S → I → ℝ) (w : S → ℝ),
    psBase w → ∀ z, 0 < psZ A w z

def PsRawDerivStatement : Prop :=
  ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (j : I) (l : ℕ),
    HasDerivAt (fun t => psRaw A w (psStep z j t) j l) (psRaw A w z j (l+1)) 0

def PsLogDerivStatement : Prop :=
  ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ), psBase w → ∀ z j,
    HasDerivAt (fun t => Real.log (psZ A w (psStep z j t))) (psMean A w z j) 0 ∧
    HasDerivAt (fun t => psMean A w (psStep z j t) j) (psVar A w z j) 0

def PsLogRuleStatement : Prop :=
  PsZPositiveStatement → PsRawDerivStatement → PsLogDerivStatement

def PsSmoothStatement : Prop :=
  PsZPositiveStatement → ∀ (I S : Type) [Fintype I] [Fintype S] (P : PsBlock I S),
    P.valid → ContDiff ℝ 2 P.f

def PsLineRuleStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ)
    (g h : (I → ℝ) → I → ℝ), ContDiff ℝ 2 f →
    (∀ z j, HasDerivAt (fun t => f (psStep z j t)) (g z j) 0) →
    (∀ z j, HasDerivAt (fun t => g (psStep z j t) j) (h z j) 0) →
    ∀ z j, fderiv ℝ f z (Pi.single j 1) = g z j ∧ secondDir f z (Pi.single j 1) = h z j

def PsBlockFormulaStatement : Prop :=
  ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] (P : PsBlock I S),
    P.valid → ∀ z j, fderiv ℝ P.f z (Pi.single j 1) = P.f z * P.g z j ∧
      secondDir P.f z (Pi.single j 1) = P.f z * (P.g z j ^ 2 + P.h z j)

def PsBlockRuleStatement : Prop :=
  PsLogDerivStatement → PsLineRuleStatement → PsZPositiveStatement →
    PsSmoothStatement → PsBlockFormulaStatement

def PsVarianceStatement : Prop :=
  PsZPositiveStatement → ∀ (I S : Type) [Fintype I] [Fintype S] (A : S → I → ℝ)
    (w : S → ℝ), psBase w → ∀ z j, 0 ≤ psVar A w z j

def PsMomentBoundStatement : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (A : S → I → ℝ)
    (w : S → ℝ) (M : Finset I) (D : ℝ), psBase w → (∀ h, psEnergy M (A h) ≤ D) →
    ∀ z, psEnergy M (psMean A w z) ≤ D ∧ ∑ j ∈ M, |psVar A w z j| ≤ D

def PsSumVarianceStatement : Prop :=
  PsZPositiveStatement → PsVarianceStatement → PsMomentBoundStatement

def PsGradientBoundStatement : Prop :=
  PsMomentBoundStatement →
    ∀ (I S : Type) [Fintype I] [Fintype S] (P : PsBlock I S) M T D,
      P.valid → P.control M T D → ∀ z,
        psEnergy M (P.g z) + (∑ j ∈ M, |P.h z j|) ≤ 20*T^2*D

def PsTraceStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ) (M : Finset I) (c : ℝ),
    (∀ z, |∑ j ∈ M, secondDir f z (Pi.single j 1)| ≤ 2*c*f z) →
    ∀ s ∈ Icc (0:ℝ) 1,
      Integrable (fun z => f (heatPoint (psStart M) 1 s z)) (iid I).toMeasure →
      (∀ j, Integrable (fun z => secondDir f (heatPoint (psStart M) 1 s z)
        (Pi.single j 1)) (iid I).toMeasure) →
      |heatRate (psStart M) 1 f s| ≤ c * heatMean (psStart M) 1 f s

def PsLogSizeStatement : Prop :=
  PsZPositiveStatement → ∀ (I S : Type) [Fintype I] [Fintype S]
    (A : S → I → ℝ) (w : S → ℝ), psBase w →
      ∃ K : ℝ, 0 < K ∧ ∀ z, |Real.log (psZ A w z)| ≤ K * (1 + ∑ j, |z j|)

def PsBlockSizeStatement : Prop :=
  PsZPositiveStatement → PsLogSizeStatement → PsMomentBoundStatement →
    ∀ (I S : Type) [Fintype I] [Fintype S] (P : PsBlock I S), P.valid →
      ∃ K : ℝ, 0 < K ∧ ∀ z, P.f z ≤ envelope K z ∧ ∀ j, |P.g z j| + |P.h z j| ≤ K

def PsDominationStatement : Prop :=
  PsZPositiveStatement → PsLogSizeStatement → PsMomentBoundStatement →
    PsBlockSizeStatement → PsBlockFormulaStatement →
    ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] (P : PsBlock I S),
      P.valid → heatDomination P.f

def PsGronwallStatement : Prop :=
  ∀ (f g : ℝ → ℝ) (c : ℝ),
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g s) (Icc 0 1) s) →
    (∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ c * f s) →
      f 1 ≤ Real.exp c * f 0 ∧ f 0 ≤ Real.exp c * f 1

def PsBlockTraceStatement : Prop :=
  PsBlockFormulaStatement → PsMomentBoundStatement → PsGradientBoundStatement →
    ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] (P : PsBlock I S) M T D,
      P.valid → P.control M T D → ∀ z,
        |∑ j ∈ M, secondDir P.f z (Pi.single j 1)| ≤ 2*(10*T^2*D)*P.f z

def psCompare (μ : Measure (I → ℝ)) (f : (I → ℝ) → ℝ) (M : Finset I) (c : ℝ) : Prop :=
  let f₀ := fun z => f (heatPoint (psStart M) 1 0 z)
  Integrable f μ ∧ Integrable f₀ μ ∧
    (∫ z, f z ∂μ) ≤ Real.exp c * ∫ z, f₀ z ∂μ ∧
    (∫ z, f₀ z ∂μ) ≤ Real.exp c * ∫ z, f z ∂μ

def PsHeatComparisonStatement : Prop :=
  ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] (P : PsBlock I S) M T D,
    P.valid → P.control M T D → psCompare (iid I).toMeasure P.f M (10*T^2*D)

end Parisi
