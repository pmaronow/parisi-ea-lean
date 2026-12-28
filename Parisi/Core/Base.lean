module
public import Parisi.Core.Targets
public import Mathlib.Data.Sym.Card
public import Mathlib.Probability.ConditionalProbability

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi

abbrev Profile (V : Type) := V → V → ℝ
abbrev Edge (V : Type) := {e : Sym2 V // ¬ e.IsDiag}
abbrev Features (V : Type) := V ⊕ Edge V
abbrev Noise (V : Type) := Features V → ℝ

variable {V : Type}

def ValidProfile (K : Profile V) : Prop :=
  (∀ x y, K x y = K y x) ∧ (∀ x y, 0 ≤ K x y) ∧ ∀ x, K x x = 0

def torusK (d : Dim) (L : Side) : Profile (Torus d L) :=
  fun x y => if torusDist x y = 1 then (2 * (d.val : ℝ))⁻¹ else 0

def skK (V : Type) [Fintype V] [DecidableEq V] : Profile V :=
  fun x y => if x = y then 0 else (Fintype.card V : ℝ)⁻¹

def restrictProfile (K : Profile V) (s : Finset V) : Profile s :=
  fun x y => K x.val y.val

def cavityProfile (K : Profile V) (i : V) : Profile {j // j ≠ i} :=
  fun x y => K x.val y.val

def edgeEntry (K : Profile V) (e : Edge V) : ℝ :=
  Sym2.lift ⟨fun i j => (K i j + K j i) / 2, fun _ _ => by simp only [add_comm]⟩ e.val

def edgeSign (σ : Spin V) (e : Edge V) : ℝ :=
  Sym2.lift ⟨fun i j => sign (σ i) * sign (σ j), fun _ _ => mul_comm _ _⟩ e.val

def feature (σ : Spin V) : Features V → ℝ := Sum.elim (fun i => sign (σ i)) (edgeSign σ)

def amplitudes (p : Parameters) (K : Profile V) : Features V → ℝ :=
  Sum.elim (fun _ => Real.sqrt p.γ) (fun e => Real.sqrt (p.t * edgeEntry K e))

def iid (I : Type) : Law (I → ℝ) :=
  (Measure.infinitePi fun _ : I => gaussianReal 0 1).toProbabilityMeasure

def u (σ : ℕ → Spin V) (i j : ℕ) (x : V) : ℝ := sign (σ i x) * sign (σ j x)

def weighted [Fintype V] (w : V → ℝ) (σ : ℕ → Spin V) (i j : ℕ) : ℝ :=
  ∑ x, w x * u σ i j x

def mean [Fintype V] (a : V → ℝ) : ℝ := (∑ x, a x) / Fintype.card V

def partition [Fintype V] [DecidableEq V] (H : Spin V → ℝ) : ℝ :=
  ∑ σ, Real.exp (H σ)

structure SpinKernel (V Ω : Type) where
  hamiltonian : Ω → Spin V → ℝ

variable {Ω : Type}

def SpinKernel.realized [Fintype V] [DecidableEq V] (K : SpinKernel V Ω) (z : Ω) :
    Law (Spin V) := boltzmann (K.hamiltonian z)

def SpinKernel.ensemble [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (K : SpinKernel V Ω) (P : Law Ω) : Ensemble V := P.map K.realized

def SpinKernel.tilt (K : SpinKernel V Ω) (f : Ω → Spin V → ℝ) : SpinKernel V Ω :=
  ⟨fun z σ => K.hamiltonian z σ + f z σ⟩

def SpinKernel.fix [DecidableEq V] (K : SpinKernel V Ω) (B : Finset V) (s : Spin B) :
    SpinKernel {x // x ∉ B} Ω :=
  ⟨fun z τ => K.hamiltonian z fun x => if h : x ∈ B then s ⟨x,h⟩ else τ ⟨x,h⟩⟩

def pinEvent (B : Finset V) : Set (Spin V) := {σ | ∀ x ∈ B, σ x = true}

def pinned (G : Law (Spin V)) (B : Finset V) : Law (Spin V) :=
  if h : G.toMeasure (pinEvent B) = 0 then diracProba (fun _ => true)
  else ⟨ProbabilityTheory.cond G.toMeasure (pinEvent B), cond_isProbabilityMeasure h⟩

def SpinKernel.conditionPlus [Fintype V] [DecidableEq V] (K : SpinKernel V Ω)
    (B : Finset V) (z : Ω) : Law (Spin V) := pinned (K.realized z) B

section Finite
variable [Fintype V] [DecidableEq V]

def amplitudeEnergy (a z : Noise V) (σ : Spin V) : ℝ :=
  ∑ e, a e * z e * feature σ e

def profileEnergy (p : Parameters) (K : Profile V) : Noise V → Spin V → ℝ :=
  amplitudeEnergy (amplitudes p K)

def profileKernel (p : Parameters) (K : Profile V) : SpinKernel V (Noise V) :=
  ⟨profileEnergy p K⟩

def profileEnsemble (p : Parameters) (K : Profile V) : Ensemble V :=
  (profileKernel p K).ensemble (iid (Features V))

def deleteSite (p : Parameters) (K : Profile V) (i : V) :
    SpinKernel {j // j ≠ i} (Noise {j // j ≠ i}) :=
  profileKernel p (cavityProfile K i)

def pressure (p : Parameters) (K : Profile V) : ℝ :=
  (∫ z, Real.log (partition (profileEnergy p K z)) ∂(iid (Features V)).toMeasure) /
    Fintype.card V

end Finite

end Parisi
