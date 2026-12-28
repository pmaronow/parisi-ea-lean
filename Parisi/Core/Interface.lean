module
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Contracts

def GeometryStatement : Prop :=
  ∀ d : Dim,
    GraphDistance (latticeDist (d := d)) ∧
    (∀ A : Finset (Lattice d), ∀ᶠ L : Side in atTop, Set.InjOn (reduceSide (d := d) L) (A : Set (Lattice d))) ∧
    ∀ L : Side, GraphDistance (torusDist (d := d) (L := L)) ∧
      Fintype.card (Torus d L) = L.val ^ d.val ∧
      (∀ x y : Lattice d, torusDist (reduceSide L x) (reduceSide L y) ≤ latticeDist x y) ∧
      (∀ x : Torus d L, (neighbors x).val.card = 2 * d.val ∧
        ∀ y, y ∈ (neighbors x).val ↔ torusDist x y = 1) ∧
      (∀ x y z : Torus d L, torusDist (x+z) (y+z) = torusDist x y) ∧
      (∀ π b (x y : Torus d L), torusDist (permuteAxes π b x) (permuteAxes π b y) =
        torusDist x y) ∧
      (∀ x y : Torus d L, torusDist x y ≤ d.val * (L.val / 2)) ∧
      Function.Injective (fun z : Torus d L × Axis d => Sym2.mk z.1 (z.1 + axis z.2))

def SpinKernelStatement : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ),
    0 < partition H ∧ fullSpinSupport (boltzmann H) ∧
    (∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H) ∧
    (IsEmpty V → (∀ σ, H σ = 0) → partition H = 1) ∧
    ∀ B : Finset V, 0 < (boltzmann H).toMeasure (pinEvent B) ∧
      pinned (boltzmann H) B =
        (boltzmann (H ∘ joinFixed B (fun _ => true))).map (joinFixed B (fun _ => true))) ∧
  (∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (K : SpinKernel V Ω), (∀ σ, Measurable fun ω => K.hamiltonian ω σ) →
    Measurable K.realized ∧ ∀ B, Measurable (K.conditionPlus B)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    Measurable (profileKernel p K).realized ∧
    Integrable (fun z => Real.log (partition (profileEnergy p K z))) (iid (Features V)).toMeasure ∧
    ∀ i : V, ∀ z, ∀ τ, (deleteSite p K i).hamiltonian z τ =
      profileEnergy p (cavityProfile K i) z τ) ∧
  (∀ p d L, Measurable (gibbs (d := d) (L := L) p) ∧
    Measurable (fun ω : Disorder d (Torus d L) =>
      (ω ∘ reduceSide L, (gibbs p ω).map fun σ => σ ∘ reduceSide L)))

def ReplicasStatement : Prop :=
  (∀ (X : Type) [MeasurableSpace X], Measurable (replicas (X := X)) ∧
    ∀ (G : Law X) (n : ℕ) (e : Fin n → ℕ), Function.Injective e →
      ((replicas G).map (fun σ => sampleAt σ e)).toMeasure =
        Measure.pi (fun _ : Fin n => G.toMeasure)) ∧
  (∀ (X : Type) [MeasurableSpace X] (G : Law X) (n m : ℕ) (e : Fin n → ℕ) (r : Fin m → ℕ),
    Disjoint (Set.range e) (Set.range r) →
    ∀ (F : (Fin n → X) → ℝ) (H : (Fin m → X) → ℝ),
      Integrable (fun σ => F (sampleAt σ e)) (replicas G).toMeasure →
      Integrable (fun σ => H (sampleAt σ r)) (replicas G).toMeasure →
      (∫ σ, F (sampleAt σ e) * H (sampleAt σ r) ∂(replicas G).toMeasure) =
        replicaEval G e F * replicaEval G r H) ∧
  (∀ (V : Type) [Countable V] [DecidableEq V] (A : Finset V) (n : ℕ)
      (F : (Fin n → Spin A) → ℝ), Continuous (finiteSpinTest A n F) ∧
    ∀ G : Law (Spin V), finiteSpinTest A n F G =
      ∫ σ, F (fun i x => σ i.val x.val) ∂(replicas G).toMeasure) ∧
  (∀ (V : Type) [Countable V] (A : Window V),
    Continuous (window A) ∧ Measurable (conditional A) ∧ Continuous (conditional A) ∧
    ∀ σ i j, (window A σ i j).val =
      (∑ x ∈ A.val, u σ i j x) / A.val.card) ∧
  (∀ (V : Type) [Countable V] (k : ℕ) (A : Fin k → Window V) (P : Ensemble V),
    IsProbabilityMeasure (windowJoint A P) ∧
    ∀ f : C(Fin k → Arr, ℝ), Continuous (jointEvaluation A f) ∧
      (∫ R, f R ∂windowJoint A P) = average P (fun σ => f fun i => window (A i) σ)) ∧
  (∀ (V : Type) [Fintype V] (w : V → ℝ), (∀ i, 0 ≤ w i) →
    ∀ (σ : ℕ → Spin V) (n : ℕ) (a : Fin n → ℝ),
      (∑ i, ∑ j, a i * a j * weighted w σ i.val j.val) =
        ∑ x, w x * (∑ i, a i * sign (σ i.val x)) ^ 2)

def WeakLawsStatement : Prop :=
  (∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X], BorelSpace (Law X) ∧
      ∀ (P : Dim → Law X) (Q : Law X), WeakTests P Q ↔ Tendsto P atTop (𝓝 Q)) ∧
  (∀ (C : ℝ) (k : ℕ) (P : Dim → Law (Fin k → Overlaps C)) (Q : Law (Fin k → Overlaps C)),
    WeakTests P Q ↔ TestBlocks P Q) ∧
  (∀ k (P : Dim → Law (Fin k → Law Signed)) (Q : Law (Fin k → Law Signed)),
    WeakTests P Q ↔ TestMoments P Q) ∧
  (∀ k (P : Dim → Law (Fin k → Law Signed)) (Q : Law (Fin k → Law Signed)),
    WeakTests P Q → ∀ O, IsOpen O → ∀ t : ℝ, t < Q.toMeasure.real O →
      ∀ᶠ d in atTop, t ≤ (P d).toMeasure.real O) ∧
  (∀ I : Set ℝ, IsOpen I → ∀ c : ℝ, IsOpen {G : Law Signed |
      c < G.toMeasure.real {x | x.val ∈ I}}) ∧
  Continuous onSigned ∧ Function.Injective onSigned

def UniformLimitsStatement : Prop :=
  (∀ (I : Dim → Type) (r : ∀ d, I d → ℝ) (b : ℝ),
    (∀ᶠ d in atTop, Nonempty (I d)) →
    (UniformLimit r b ↔ ∀ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i, y d = r d i) →
      Tendsto y atTop (𝓝 b))) ∧
  (∀ (r : Dim → Side → ℝ) (a b : ℝ), 0 < a →
    ((∀ L : Dim → Side, (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ scale d a) →
      Tendsto (fun d => r d (L d)) atTop (𝓝 b)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |r d L - b| ≤ ε))) ∧
  (∀ (r : Dim → Side → ℝ) (a b : ℝ), 0 < a →
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |r d L - b| ≤ ε) ↔
    Tendsto (fun d => sSup {v : ℝ | ∃ L : Side, (L.val : ℝ) ≤ scale d a ∧ v = |r d L - b|})
      atTop (𝓝 0)))

def ScalesStatement : Prop :=
  (∀ d a b, scale d a * scale d b = scale d (a+b)) ∧
  ∀ a : ℝ, 0 < a →
    Tendsto (fun d => scale d a) atTop atTop ∧
    (∀ C : ℝ, Tendsto (fun d : Dim => Real.rpow d.val C / scale d a) atTop (𝓝 0)) ∧
    (∀ᶠ d in atTop, 3 ≤ scale d a ∧ scale d a + 2 ≤ scale d (a+1) ∧
      (d.val : ℝ) * ⌈scale d a⌉₊ ≤ scale d (a+1)) ∧
    ∀ (L : Dim → Side), (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ scale d a) →
      Admissible (fun _ => torusDist) (fun d (_ : Fin 1) => whole d (L d))

def TorusProfileStatement : Prop :=
  ∀ (p : Parameters) d L, ValidProfile (torusK d L) ∧
    profileEnsemble p (torusK d L) = finite p d L ∧
    (∀ x, (∑ y, torusK d L x y) = 1 ∧ (∑ y, torusK d L y x) = 1 ∧
      (∑ y, torusK d L x y ^ 2) = 1 / (2 * d.val : ℝ) ∧
      ∀ σ i j, weighted (torusK d L x) σ i j = (window (neighbors x) σ i j).val) ∧
    ∀ a : Torus d L, (finite p d L).map
      (fun G => G.map fun σ x => σ (a+x)) = finite p d L

end Parisi.Contracts
