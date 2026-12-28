module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi.Heat

def amp (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ z, g (t * z) ∂standard

def scalarTest (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ ∃ C : ℝ, 0 < C ∧ ∀ x,
    |g x| ≤ Real.exp (C * (1 + |x|)) ∧
    |deriv g x| ≤ Real.exp (C * (1 + |x|)) ∧
    |deriv (deriv g) x| ≤ Real.exp (C * (1 + |x|))

def varDeriv (g : ℝ → ℝ) (u : ℝ) : Prop :=
  HasDerivWithinAt (fun a => amp g (Real.sqrt a))
    (amp (deriv (deriv g)) (Real.sqrt u) / 2) (Ici 0) u

def BoundedHeatStatement : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ 2 g →
    (∃ K : ℝ, ∀ x, |deriv g x| ≤ K ∧ |deriv (deriv g) x| ≤ K) →
    ∀ u : ℝ, 0 ≤ u → varDeriv g u

def ScaledPartsStatement : Prop :=
  ∀ (g : ℝ → ℝ) (t : ℝ), ContDiff ℝ 2 g →
    Integrable (fun z => deriv g (t * z)) standard →
    Integrable (fun z => z * deriv g (t * z)) standard →
    Integrable (fun z => deriv (deriv g) (t * z)) standard →
    (∫ z, z * deriv g (t * z) ∂standard) = t * amp (deriv (deriv g)) t

def RootZeroStatement : Prop :=
  ∀ g : ℝ → ℝ,
    (∀ t, HasDerivAt (amp g) (t * amp (deriv (deriv g)) t) t) →
    ContinuousAt (amp (deriv (deriv g))) 0 → varDeriv g 0

def RootPositiveStatement : Prop :=
  ∀ g : ℝ → ℝ,
    (∀ t, HasDerivAt (amp g) (t * amp (deriv (deriv g)) t) t) →
    Continuous (amp (deriv (deriv g))) → ∀ u : ℝ, 0 < u → varDeriv g u

def ScalarBoundStatement : Prop :=
  ∀ C R : ℝ, 0 < C → 0 < R → ∃ B : ℝ → ℝ, Integrable B standard ∧
    ∀ t : ℝ, |t| ≤ R → ∀ z : ℝ,
      (1 + |z|) * Real.exp (C * (1 + |t * z|)) ≤ B z

def ampControl (g : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ B : ℝ → ℝ, Integrable B standard ∧
    ∀ t : ℝ, |t| ≤ R → ∀ z : ℝ,
      |g (t * z)| ≤ B z ∧ |deriv g (t * z)| ≤ B z ∧
      |deriv (deriv g) (t * z)| ≤ B z ∧ |z * deriv g (t * z)| ≤ B z

def AmpControlStatement : Prop :=
  ∀ g : ℝ → ℝ, scalarTest g → ampControl g

def AmpRegularStatement : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → ampControl g →
    Continuous (amp (deriv (deriv g))) ∧ ∀ t,
      Integrable (fun z => g (t * z)) standard ∧
      Integrable (fun z => deriv g (t * z)) standard ∧
      Integrable (fun z => deriv (deriv g) (t * z)) standard

def AmpDifferentiateStatement : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ 2 g →
    (∀ R : ℝ, 0 < R → ∃ B : ℝ → ℝ, Integrable B standard ∧
      ∀ t : ℝ, |t| ≤ R → ∀ z : ℝ, |z * deriv g (t * z)| ≤ B z) →
    ∀ t, Integrable (fun z => g (t * z)) standard →
      Integrable (fun z => z * deriv g (t * z)) standard ∧
      HasDerivAt (amp g) (∫ z, z * deriv g (t * z) ∂standard) t

def SignedHeatStatement : Prop :=
  ∀ g : ℝ → ℝ, scalarTest g → Continuous (amp (deriv (deriv g))) ∧
    ∀ t, HasDerivAt (amp g) (t * amp (deriv (deriv g)) t) t

def JetIntegrableStatement : Prop :=
  ∀ g : ℝ → ℝ, scalarTest g → ∀ t,
    Integrable (fun z => g (t * z)) standard ∧
    Integrable (fun z => deriv (deriv g) (t * z)) standard

def CutoffStatement : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → ∃ b : ℝ → ℝ, ContDiff ℝ 2 b ∧
    (∀ x : ℝ, |x| ≤ 1 → b x = g x) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x, |b x| ≤ K ∧ |deriv b x| ≤ K ∧ |deriv (deriv b) x| ≤ K

def CutoffGrowthStatement : Prop :=
  ∀ g b : ℝ → ℝ, scalarTest g → ContDiff ℝ 2 b →
    (∃ K : ℝ, 0 < K ∧ ∀ x, |b x| ≤ K ∧ |deriv b x| ≤ K ∧ |deriv (deriv b) x| ≤ K) →
    scalarTest b ∧ scalarTest (g - b)

def RecombineStatement : Prop :=
  ∀ g b : ℝ → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 b →
    (∀ t, Integrable (fun z => b (t * z)) standard ∧
      Integrable (fun z => deriv (deriv b) (t * z)) standard) →
    (∀ t, Integrable (fun z => (g - b) (t * z)) standard ∧
      Integrable (fun z => deriv (deriv (g - b)) (t * z)) standard) →
    ∀ u, varDeriv b u → varDeriv (g - b) u → varDeriv g u

def ScalarStatement : Prop :=
  ∀ g : ℝ → ℝ, scalarTest g → ∀ u : ℝ, 0 ≤ u → varDeriv g u

end Parisi.Heat
