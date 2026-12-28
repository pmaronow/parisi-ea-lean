module
public import Parisi.Regression.Statements.Residual
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Parisi
open Local Contracts

variable {C : Radius} {V X : Type}

def regTagged [MeasurableSpace X] (G : X → Law (Spin V)) (x : X) :=
  (replicas (G x)).toMeasure.map (Prod.mk x)

def regJoint [MeasurableSpace X] (μ : Measure X) (G : X → Law (Spin V)) :=
  μ.bind (regTagged G)

def regSampling [MeasurableSpace X] (μ : Measure X) (G : X → Law (Spin V)) : Prop :=
  Measurable G ∧ Measurable (fun x => replicas (G x)) ∧ Measurable (regTagged G) ∧
  IsProbabilityMeasure (regJoint μ G) ∧
  (∀ f : X × RegSample V → ℝ≥0∞, Measurable f →
    (∫⁻ y, f y ∂regJoint μ G) = ∫⁻ x, ∫⁻ τ, f (x, τ) ∂(replicas (G x)).toMeasure ∂μ) ∧
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : X × RegSample V → E), StronglyMeasurable f →
      (Integrable f (regJoint μ G) ↔
        (∀ᵐ x ∂μ, Integrable (fun τ => f (x, τ)) (replicas (G x)).toMeasure) ∧
        Integrable (fun x => ∫ τ, ‖f (x, τ)‖ ∂(replicas (G x)).toMeasure) μ) ∧
      (Integrable f (regJoint μ G) →
        (∫ y, f y ∂regJoint μ G) = ∫ x, ∫ τ, f (x, τ) ∂(replicas (G x)).toMeasure ∂μ)

def regG [Fintype V] [DecidableEq V] (a z : Noise V) :=
  boltzmann (amplitudeEnergy a z)

def regQ [Fintype V] [DecidableEq V] (a : Noise V) :=
  regJoint (iid (Features V)).toMeasure (regG a)

def regPlain (p : Parameters) (s : RegSite C) := amplitudes p (cavityProfile s.D.K s.i)

def regShift (p : Parameters) (s : RegSite C) : Noise s.U :=
  Sum.elim (fun j => Real.sqrt (p.γ + regV p s j)) (fun e => regPlain p s (Sum.inr e))

def regLaw (p : Parameters) (s : RegSite C) := regQ (regShift p s)

abbrev RegInput (V : Type) := Noise V × (V → ℝ)
abbrev RegEnv (V : Type) := (Edge V → ℝ) × (V → ℝ) × (V → ℝ)
abbrev RegMark (V : Type) := (V → ℝ) × RegSample V

abbrev regBase (V : Type) := (iid (Features V)).toMeasure.prod (iid V).toMeasure

def regTilt (p : Parameters) (s : RegSite C) (x : RegInput s.U) :=
  tiltAt p s.D.K s.i x.1 x.2

def regOriginal (p : Parameters) (s : RegSite C) := regJoint (regBase s.U) (regTilt p s)

def regFresh (p : Parameters) (s : RegSite C) := (regLaw p s).prod (iid s.U).toMeasure

def regEnv (pair : (V ⊕ V → ℝ) → (V → ℝ) × (V → ℝ)) (x : RegInput V) : RegEnv V :=
  (fun e => x.1 (Sum.inr e), pair (Sum.elim (fun j => x.1 (Sum.inl j)) x.2))

def regPhysical (p : Parameters) (s : RegSite C) (y : RegEnv s.U) : Law (Spin s.U) :=
  boltzmann (amplitudeEnergy (Sum.elim (fun _ => 1) (fun e => regPlain p s (Sum.inr e)))
    (Sum.elim y.2.1 y.1))

def regOldMap (p : Parameters) (s : RegSite C)
    (y : RegInput s.U × RegSample s.U) : RegMark s.U :=
  (fun j => Real.sqrt (regV p s j) * y.1.2 j, y.2)

def regNewMap (p : Parameters) (s : RegSite C)
    (y : RegObs s.U × (s.U → ℝ)) : RegMark s.U := (regJ p s y.1.1 y.2, y.1.2)

def regTransport (p : Parameters) (s : RegSite C) : Prop :=
  regSampling (regBase s.U) (regTilt p s) ∧
  regSampling (iid (Features s.U)).toMeasure (regG (regShift p s)) ∧
  Measurable (regOldMap p s) ∧ Measurable (regNewMap p s) ∧
  (regOriginal p s).map (regOldMap p s) = (regFresh p s).map (regNewMap p s)

def regSplit (I J : Type) : Prop :=
  MeasurePreserving (fun z : I ⊕ J → ℝ => (fun i => z (Sum.inl i), fun j => z (Sum.inr j)))
    (iid (I ⊕ J)).toMeasure ((iid I).toMeasure.prod (iid J).toMeasure)

def RegIndependentStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J], regSplit I J

def RegBoltzmannStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    Measurable (boltzmann (X := Spin V)) ∧
    ∀ (a z : Noise V) (σ : Spin V), (regG a z).toMeasure.real {σ} = spinWeight a z σ

def RegTaggedStatement : Prop :=
  ∀ (X Y V : Type) [MeasurableSpace X] [MeasurableSpace Y] (G : X → Law (Spin V))
    (g : X → Y), Measurable (fun x => replicas (G x)) → Measurable g →
    Measurable (fun x => (replicas (G x)).toMeasure.map (Prod.mk (g x)))

def RegIntegrationStatement : Prop :=
  ∀ (X V : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (G : X → Law (Spin V)), Measurable G → Measurable (fun x => replicas (G x)) →
      Measurable (regTagged G) → regSampling μ G

def RegKernelMapsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    Measurable (boltzmann (X := Spin s.U)) →
      Measurable (regPhysical p s) ∧ Measurable (regTilt p s) ∧
      (∀ a : Noise s.U, Measurable (regG a)) ∧
      Measurable (regOldMap p s) ∧ Measurable (regNewMap p s) ∧
      Measurable (shiftedPair p.γ (regV p s)) ∧ Measurable (regressedPair p.γ (regV p s))

def RegHamiltonianStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (x : RegInput s.U),
    regTilt p s x = regPhysical p s (regEnv (shiftedPair p.γ (regV p s)) x) ∧
    regG (regShift p s) x.1 = regPhysical p s (regEnv (regressedPair p.γ (regV p s)) x)

def RegEnvironmentStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], regSplit V (Edge V) → regSplit V V →
    ∀ f g : (V ⊕ V → ℝ) → (V → ℝ) × (V → ℝ), Measurable f → Measurable g →
    (iid (V ⊕ V)).map f = (iid (V ⊕ V)).map g →
      (regBase V).map (regEnv f) = (regBase V).map (regEnv g)

def regMarkLaw {V : Type} (P : Measure (RegEnv V)) (G : RegEnv V → Law (Spin V)) :=
  P.bind fun y => (replicas (G y)).toMeasure.map (Prod.mk y.2.2)

def RegOriginalImageStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regSampling (regBase s.U) (regTilt p s) → Measurable (regOldMap p s) →
    Measurable (shiftedPair p.γ (regV p s)) →
    Measurable (fun y => (replicas (regPhysical p s y)).toMeasure.map (Prod.mk y.2.2)) →
    (∀ x, regTilt p s x = regPhysical p s (regEnv (shiftedPair p.γ (regV p s)) x)) →
    (regOriginal p s).map (regOldMap p s) =
      regMarkLaw ((regBase s.U).map (regEnv (shiftedPair p.γ (regV p s)))) (regPhysical p s)

def RegFreshImageStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regSampling (iid (Features s.U)).toMeasure (regG (regShift p s)) →
    Measurable (regNewMap p s) → Measurable (regressedPair p.γ (regV p s)) →
    Measurable (fun y => (replicas (regPhysical p s y)).toMeasure.map (Prod.mk y.2.2)) →
    (∀ x : RegInput s.U, regG (regShift p s) x.1 =
      regPhysical p s (regEnv (regressedPair p.γ (regV p s)) x)) →
    (regFresh p s).map (regNewMap p s) =
      regMarkLaw ((regBase s.U).map (regEnv (regressedPair p.γ (regV p s)))) (regPhysical p s)

def RegSamplingStatement : Prop :=
  ReplicasStatement → ∀ (X V : Type) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (G : X → Law (Spin V)), Measurable G → regSampling μ G

def RegSampleSiteStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regSampling (regBase s.U) (regTilt p s) ∧
    ∀ a : Noise s.U, regSampling (iid (Features s.U)).toMeasure (regG a)

def RegTransportStatement : Prop :=
  ReplicasStatement → ShiftedFieldsStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C), regTransport p s

end Parisi
