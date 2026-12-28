module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local

def LowerRowDefectStatement : Prop :=
  ∀ S : System, |mean (row S.K) - 1| ≤ Real.sqrt (defect S.K)

def LowerRowLimitStatement : Prop :=
  ∀ (C : Radius) (D : ℕ → System), regular C D →
    Tendsto (fun n => mean (row (D n).K)) atTop (𝓝 1)

def LowerCorrectionStatement : Prop :=
  ∀ (p : Parameters) (S : System),
    increment p S.K - p.t / 4 * (first p S.K - second p S.K) =
      atField p (barI p S.K) - p.t / 4 * (mean (row S.K) - second p S.K)

def LowerTrialBoundStatement : Prop :=
  ∀ (p : Parameters) (Y : Law OrderLaw),
    optimum p ≤ ∫ ν, functional p ν ∂Y.toMeasure

def LowerSignErrorStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    Tendsto (fun n => p.t / 4 * (C.val * Real.sqrt (defect (D n).K) + thin (D n).K))
      atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, second p (D n).K ≤
      first p (D n).K + C.val * Real.sqrt (defect (D n).K) + thin (D n).K

def LowerOneSidedStatement : Prop :=
  ∀ (A u v x y : ℕ → ℝ) (a B P : ℝ), 0 ≤ a → P ≤ B →
    Tendsto (fun n => A n - a * (u n - v n)) atTop (𝓝 B) →
    Tendsto (fun n => a * (x n + y n)) atTop (𝓝 0) →
    (∀ᶠ n in atTop, v n ≤ u n + x n + y n) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P - ε ≤ A n

def LowerAlongMixtureStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, optimum p - ε ≤ increment p (D n).K

def LowerRegularSubsequenceStatement : Prop :=
  ∀ (C : Radius) (D : ℕ → System), regular C D →
    ∀ k : ℕ → ℕ, StrictMono k → regular C (D ∘ k)

end Parisi
