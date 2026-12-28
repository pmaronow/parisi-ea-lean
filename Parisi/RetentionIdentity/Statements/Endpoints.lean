module
public import Parisi.RetentionIdentity.Statements.Statistics
public import Parisi.RetentionIdentity.Statements.Derivative
public import Parisi.RetentionIdentity.Statements.Bounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi
open Local

def riPositiveSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ), a ∈ Ioo (0 : ℝ) 1 →
    ∀ f g : Finset V → ℝ, (∀ s : Finset V, s.Nonempty → |f s| ≤ g s) →
    |distinguished a f| ≤ distinguished a g

def riAffineStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ),
    distinguished a (fun _ : Finset V => 1) = 1 →
    ∀ (g : Finset V → ℝ) (A B : ℝ),
    distinguished a (fun s => A + B * g s) = A + B * distinguished a g

def riDominationStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V), ValidProfile K →
    ∀ a ∈ Ioo (0 : ℝ) 1, ∀ (f : Finset V → ℝ) (A B : ℝ),
    (∀ s : Finset V, s.Nonempty → |f s| ≤ A + B * mean (row (retained K a s))) →
    |distinguished a f| ≤ A + B * mean (row K)

def riScaledMeanStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (a : ℝ), 0 < a →
    scaledPressure p K a = a * distinguished a (fun s => pressure p (retained K a s))

def riScaledMeanStepStatement : Prop :=
  riTotalStatement → riScaledMeanStatement

def riSmallStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∀ a ∈ Ioo (0 : ℝ) 1,
    |scaledPressure p K a| ≤ a * (Real.log 2 + p.γ / 2 + p.t / 4 * mean (row K))

def riSmallStepStatement : Prop :=
  riValidStatement → riScaledMeanStatement → riDominationStatement →
  riPressureBoundsStatement → riSmallStatement

def riPressureOneStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V),
    scaledPressure p K 1 = pressure p K

def riFullMassStepStatement : Prop :=
  riFullStatement → riPressureOneStatement

def riSqueezeStatement : Prop :=
  ∀ (F : ℝ → ℝ) (C : ℝ), (∀ a ∈ Ioo (0 : ℝ) 1, |F a| ≤ a * C) →
    Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0)

def riEndpointsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    Tendsto (scaledPressure p K) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (scaledPressure p K) (𝓝[<] (1 : ℝ)) (𝓝 (pressure p K))

def riMeanBoundStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∃ C : ℝ, ∀ a ∈ Ioo (0 : ℝ) 1,
    |meanIncrement p K a| ≤ C

def riBoundedDerivativeStatement : Prop :=
  ∀ F g : ℝ → ℝ, (∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt F (g a) a) →
    (∃ C : ℝ, ∀ a ∈ Ioo (0 : ℝ) 1, |g a| ≤ C) →
    IntegrableOn g (Ioo (0 : ℝ) 1)

def riFTCStatement : Prop :=
  ∀ (F g : ℝ → ℝ) (b : ℝ), (∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt F (g a) a) →
    IntegrableOn g (Ioo (0 : ℝ) 1) → Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) →
    Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 b) → b = ∫ a in Ioo (0 : ℝ) 1, g a

def riIntegratedStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    IntegrableOn (meanIncrement p K) (Ioo (0 : ℝ) 1) ∧
    pressure p K = ∫ a in Ioo (0 : ℝ) 1, meanIncrement p K a

end Parisi
