module
public import Parisi.CavityApproximation.Statements.Rate
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caDom {n : ℕ} (v h : ℝ) (z : CaVec n) : ℝ :=
  |terminal h| + Real.sqrt v * ∑ j, |z j|

def caInside {C : ℝ} (p : Parameters) (n : ℕ) (h : ℝ) (R : Overlaps C) : ℝ :=
  ∫ y, caF h (caRead y) ∂blockNormal p R n

def caGramClosedStatement : Prop :=
  ∀ C : ℝ, IsClosed {R : Overlaps C | Gram R}

def caFContinuousStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ h : ℝ, Continuous (caF (n := n) h)

def caActContinuousStatement : Prop :=
  ∀ (n : ℕ) (B : Fin n → CaVec n), Continuous (caAct B) ∧
    ∀ z : CaVec n, Continuous (fun D : Fin n → CaVec n => caAct D z)

def caRowBoundStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ) (R : Overlaps C) (B : Fin n → CaVec n),
    caRows (caCov p n R) B → ∀ (z : CaVec n) (i : Fin n),
      |caAct B z i| ≤ Real.sqrt (p.t*C) * ∑ j, |z j|

def caLogBoxStatement : Prop :=
  caRatioStatement → caFactorLogStatement →
    ∀ (n : ℕ), 0 < n → ∀ (h d : ℝ) (y : CaVec n), (∀ i, |y i| ≤ d) →
      |caF h y| ≤ |terminal h| + d

def caDomIntStatement : Prop :=
  GaussianStatement →
    ∀ (n : ℕ) (v h : ℝ), Integrable (caDom (n := n) v h) (iid (Fin n)).toMeasure

def caDominationStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ), 0 < n → ∀ h (B : Overlaps C → Fin n → CaVec n),
    caFactor p n B → Integrable (caDom (n := n) (p.t*C) h) (iid (Fin n)).toMeasure ∧
      ∀ R, Gram R → ∀ z, |caF h (caAct (B R) z)| ≤ caDom (p.t*C) h z

def caDomContStatement : Prop :=
  caFContinuousStatement → caActContinuousStatement → caDominationStatement →
    ∀ (p : Parameters) (C : ℝ) (n : ℕ), 0 < n → ∀ h (B : Overlaps C → Fin n → CaVec n),
    caFactor p n B →
    (∀ R, Gram R → Integrable (fun z => caF h (caAct (B R) z)) (iid (Fin n)).toMeasure) ∧
    ContinuousOn (fun R => ∫ z, caF h (caAct (B R) z) ∂(iid (Fin n)).toMeasure) {R | Gram R}

def caInsideEqStatement : Prop :=
  caFContinuousStatement → caActContinuousStatement → caRealizeStatement → caKernelFactsStatement →
    ∀ (p : Parameters) (C : ℝ) (n : ℕ), 0 < n → ∀ h (R : Overlaps C) (B : Fin n → CaVec n),
    caRows (caCov p n R) B → Integrable (fun z => caF h (caAct B z)) (iid (Fin n)).toMeasure →
      Integrable (fun y => caF h (caRead y)) (blockNormal p R n) ∧
      caInside p n h R = ∫ z, caF h (caAct B z) ∂(iid (Fin n)).toMeasure

def caInsideStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ), 0 < n → ∀ h,
    ContinuousOn (caInside (C := C) p n h) {R | Gram R}

def caExtendStatement : Prop :=
  ∀ (C : ℝ), IsClosed {R : Overlaps C | Gram R} →
    ∀ f : Overlaps C → ℝ, ContinuousOn f {R | Gram R} →
      ∃ g : C(Overlaps C, ℝ), ∀ R, Gram R → f R = g R

def caWeakTestStatement : Prop :=
  ∀ (C : ℝ) (p : Parameters) (n : ℕ) (h : ℝ) (g : C(Overlaps C, ℝ)),
    (∀ R, Gram R → caInside p n h R = g R) →
    ContinuousOn (fun P : Law (Overlaps C) => cavityN p P n h) {P | GramLaw P}

def caFiniteContinuousStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ), 0 < n → ∀ h,
    ContinuousOn (fun P : Law (Overlaps C) => cavityN p P n h) {P | GramLaw P}

def caUniformContinuousLimitStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (s : Set X) (F : ℕ → X → ℝ) (f : X → ℝ)
    (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0 < n → ContinuousOn (F n) s) →
      (∀ n, 0 < n → ∀ x ∈ s, |F n x - f x| ≤ r n) → ContinuousOn f s

def caContinuousStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ h,
    ContinuousOn (fun P : Law (Overlaps C) => cavityI p P h) {P | GramLaw P}

end Parisi
