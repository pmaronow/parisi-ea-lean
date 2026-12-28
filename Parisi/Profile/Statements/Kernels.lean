module
public import Parisi.Profile.Statements.Arrays
public import Parisi.Profile.Statements.Addition
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts Cascade

def profileBindMapStatement : Prop :=
  ∀ (A B X : Type) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    (μ : Measure A) (f : A → B) (k : B → Measure X),
    Measurable f → Measurable k → (μ.map f).bind k = μ.bind (fun a => k (f a))

def profileBindProdStatement : Prop :=
  ∀ (A B Y : Type) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (μ : Measure A) (ρ : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (k : A × B → Measure Y), Measurable k →
    (μ.prod ρ).bind k = μ.bind (fun a => ρ.bind (fun b => k (a,b)))

def profileBindSwapStatement : Prop :=
  ∀ (S B Y : Type) [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Y]
    (κ : Measure S) (ρ : Measure B) [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    (F : S × B → Y), Measurable F →
    κ.bind (fun s => ρ.map (fun b => F (s,b))) = ρ.bind (fun b => κ.map (fun s => F (s,b)))

def profileSwitchOrderStatement : Prop :=
  ∀ (A S B Y : Type) [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B]
    [MeasurableSpace Y] (μ : Measure A) (ρ : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (κ : A → Measure S) (F : S × B → Y) (L : S → Measure Y) (R : A × B → Measure Y),
    (∀ a, IsProbabilityMeasure (κ a)) → Measurable κ → Measurable F →
    Measurable L → Measurable R →
    (∀ s, L s = ρ.map (fun b => F (s,b))) →
    (∀ a b, R (a,b) = (κ a).map (fun s => F (s,b))) →
    (μ.bind κ).bind L = (μ.prod ρ).bind R

def profileLeadingStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G : Law X) (n : ℕ),
    (replicas G).toMeasure.map (fun σ (b : Fin n) => σ b.val) =
      Measure.pi (fun _ : Fin n => G.toMeasure)

def profilePiMeasStatement : Prop :=
  ∀ n : ℕ, Measurable (fun ν : Law ℝ => Measure.pi fun _ : Fin n => ν.toMeasure)

def profileReplicaImageStatement : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (G : Law T) (n : ℕ) (f : T → ℝ), Measurable f →
    (replicas G).toMeasure.map (fun σ (b : Fin n) => σ b.val) =
      Measure.pi (fun _ : Fin n => G.toMeasure) →
    (Measure.pi fun _ : Fin n => (G.map f).toMeasure) =
      (replicas G).toMeasure.map (fun σ (b : Fin n) => f (σ b.val))

def profileFiniteImageStatement : Prop :=
  ∀ (A T : Type) [MeasurableSpace A] [MeasurableSpace T] [Fintype T]
    [MeasurableSingletonClass T] (G : A → Law T) (f : A → T → ℝ),
    Measurable G → (∀ τ, Measurable (fun a => f a τ)) →
    Measurable (fun a => (G a).map (f a))

def profileNormalKernel (p : Parameters) (C : Radius) (n : ℕ) (R : Overlaps C.val) :
    Measure (Fin n → ℝ) :=
  (blockNormal p R n).map (fun y => fun i : Fin n => y i)

def profileNormalMeasStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (n : ℕ), Measurable (profileNormalKernel p C n)

variable {V : Type} [Fintype V] [DecidableEq V]

def profileNu (p : Parameters) (K : Profile V) (i : V) (e : ProfileEnv i) : Law ℝ :=
  ((deleteSite p K i).realized e.1).map (incident p K i e.2)

def profileMix (p : Parameters) (K : Profile V) (i : V) : Law (Law ℝ) :=
  (profileEnvMeasure i).toProbabilityMeasure.map (profileNu p K i)

def profileCavityRep (p : Parameters) (K : Profile V) (i : V) (a : Noise (Outside i)) :
    Measure (ℕ → Spin (Outside i)) :=
  (replicas ((deleteSite p K i).realized a)).toMeasure

def profileNuMeasStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    Measurable (profileNu p K i)

def profileCavityRepStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    Measurable (profileCavityRep p K i) ∧
    profileSample (profileEnsemble p (cavityProfile K i)) =
      (iid (Features (Outside i))).toMeasure.bind (profileCavityRep p K i)

def profileReplicaBlock (p : Parameters) (K : Profile V) (i : V) (n : ℕ)
    (x : (ℕ → Spin (Outside i)) × (Outside i → ℝ)) (b : Fin n) : ℝ :=
  incident p K i x.2 (x.1 b.val)

def profileBlockMeasStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (n : ℕ), Measurable (profileReplicaBlock p K i n)

def profileIidBlockStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (n : ℕ) (a : Noise (Outside i)) (g : Outside i → ℝ),
    (Measure.pi fun _ : Fin n => (profileNu p K i (a,g)).toMeasure) =
      (profileCavityRep p K i a).map (fun σ => profileReplicaBlock p K i n (σ,g))

end Parisi
