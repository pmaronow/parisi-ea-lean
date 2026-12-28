module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Local

abbrev Radius := {C : ℝ // 1 ≤ C}

structure System where
  V : Type
  fin : Fintype V
  dec : DecidableEq V
  inhabited : Nonempty V
  K : Profile V
  valid : ValidProfile K

attribute [instance] System.fin System.dec System.inhabited

def System.change (D : System) (K : Profile D.V) (h : ValidProfile K) : System :=
  ⟨D.V, D.fin, D.dec, D.inhabited, K, h⟩

variable {V : Type} [Fintype V]

def row (K : Profile V) (i : V) : ℝ := ∑ j, K i j

def rowSq (K : Profile V) (i : V) : ℝ := ∑ j, K i j ^ 2

def defect (K : Profile V) : ℝ := mean fun i => (row K i - 1) ^ 2

def thin (K : Profile V) : ℝ := mean (rowSq K)

def regular (C : Radius) (D : ℕ → System) : Prop :=
  (∀ n i, row (D n).K i ≤ C.val) ∧
  Tendsto (fun n => Fintype.card (D n).V) atTop atTop ∧
  Tendsto (fun n => defect (D n).K) atTop (𝓝 0) ∧
  Tendsto (fun n => thin (D n).K) atTop (𝓝 0)

def clip (C : Radius) (x : ℝ) : Box C.val :=
  have h : 0 ≤ C.val := le_trans zero_le_one C.property
  projIcc (-C.val) C.val (le_trans (neg_nonpos.mpr h) h) x

def enclose (C : Radius) (R : Arr) : Overlaps C.val := fun i j => clip C (R i j).val

def enclosed (C : Radius) (ν : OrderLaw) : Law (Overlaps C.val) :=
  (rpc ν).map (enclose C)

def flatten {X : Type} [MeasurableSpace X] (P : Law (Law X)) : Law X :=
  ⟨P.toMeasure.bind (fun G => G.toMeasure), isProbabilityMeasure_bind
    (show Measurable (fun G : Law X => G.toMeasure) from measurable_subtype_coe).aemeasurable
    (ae_of_all _ fun _ => inferInstance)⟩

def overlapLaw (C : Radius) (P : Ensemble V) (w : V → ℝ) : Law (Overlaps C.val) :=
  flatten (P.map fun G => (replicas G).map fun σ i j => clip C (weighted w σ i j))

def secondTest (C : Radius) (P : Law (Overlaps C.val)) : ℝ :=
  ∫ R, (R 0 1).val ^ 2 ∂P.toMeasure

def lawTest {C : ℝ} {n : ℕ} (f : C(Block C n, ℝ)) (P : Law (Overlaps C)) : ℝ :=
  ∫ R, f (block n R) ∂P.toMeasure

def optimum (p : Parameters) : ℝ := functional p (parisiMeasure p)

variable [DecidableEq V]

def fullLaw (p : Parameters) (C : Radius) (K : Profile V) (i : V) : Law (Overlaps C.val) :=
  overlapLaw C (profileEnsemble p K) (K i)

def minusLaw (p : Parameters) (C : Radius) (K : Profile V) (i : V) : Law (Overlaps C.val) :=
  overlapLaw C (profileEnsemble p (cavityProfile K i)) (fun j => K i j.val)

abbrev Outside (i : V) := {j : V // j ≠ i}

def incident (p : Parameters) (K : Profile V) (i : V) (g : Outside i → ℝ)
    (τ : Spin (Outside i)) : ℝ :=
  ∑ j : Outside i, Real.sqrt (p.t * K i j.val) * g j * sign (τ j)

def siteI (p : Parameters) (K : Profile V) (i : V) (h : ℝ) : ℝ :=
  ∫ a, ∫ g, Real.log (∫ τ, 2 * Real.cosh (h + incident p K i g τ)
    ∂((deleteSite p K i).realized a).toMeasure)
    ∂(iid (Outside i)).toMeasure ∂(iid (Features (Outside i))).toMeasure

def barI (p : Parameters) (K : Profile V) (h : ℝ) : ℝ := mean fun i => siteI p K i h

def atField (p : Parameters) (F : ℝ → ℝ) : ℝ := ∫ h, F h ∂gaussianReal 0 p.γ.toNNReal

def mixI (p : Parameters) (Y : Law OrderLaw) (h : ℝ) : ℝ :=
  ∫ ν, phi p ν h ∂Y.toMeasure

def pairQ (p : Parameters) (K : Profile V) (i j : V) : ℝ :=
  ∫ G, twoPoint G i j ^ 2 ∂(profileEnsemble p K).toMeasure

def first (p : Parameters) (K : Profile V) : ℝ :=
  mean fun i => average (profileEnsemble p K) fun σ => u σ 0 1 i * weighted (K i) σ 0 1

def second (p : Parameters) (K : Profile V) : ℝ :=
  mean fun i => average (profileEnsemble p K) fun σ => weighted (K i) σ 0 1 ^ 2

def correction (p : Parameters) (K : Profile V) : ℝ :=
  p.t / 4 * (mean (row K) - first p K)

def increment (p : Parameters) (K : Profile V) : ℝ := atField p (barI p K) - correction p K

def transposition (p : Parameters) (K : Profile V) (x y : V) : ℝ :=
  ∑ j ∈ (Finset.univ.erase x).erase y, (K x j - K y j) * (pairQ p K x j - pairQ p K y j)

def amplitudeCost (p : Parameters) (K K' : Profile V) : ℝ :=
  ∑ e : Edge V, (amplitudes p K (Sum.inr e) - amplitudes p K' (Sum.inr e)) ^ 2

def oddField (p : Parameters) (K : Profile V) (ψ : ℝ → ℝ) : ℝ :=
  ∫ z, ∫ σ, mean (fun i => ψ (Real.sqrt p.γ * z (Sum.inl i)) * sign (σ i))
    ∂((profileKernel p K).realized z).toMeasure ∂(iid (Features V)).toMeasure

def convergesToMixture (p : Parameters) (C : Radius) (D : ℕ → System) (Y : Law OrderLaw) : Prop :=
  ∀ f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ),
    Tendsto (fun n => mean (fun i =>
      f (fullLaw p C (D n).K i, minusLaw p C (D n).K i))) atTop
      (𝓝 (∫ ν, f (enclosed C ν, enclosed C ν) ∂Y.toMeasure))

abbrev Pairs (n : ℕ) := {k : Fin n × Fin n // k.1 < k.2}

abbrev Test (n : ℕ) := (Pairs n → ℝ) → ℝ

def readOff {n : ℕ} (F : Test n) (R : ℕ → ℕ → ℝ) : ℝ :=
  F (fun i => R i.val.1.val i.val.2.val)

def fourier (p : Parameters) (ω x : ℝ) : ℂ :=
  Complex.exp (↑(-2 * ω * p.t * x) * Complex.I)

def phase (ω x : ℝ) : ℂ := Complex.exp (↑(ω * x) * Complex.I)

def fullMean (p : Parameters) (K : Profile V) (i : V) {n : ℕ} (F : Test n) : ℝ :=
  average (profileEnsemble p K) (fun σ => readOff F (weighted (K i) σ))

def fieldAtSite (p : Parameters) (K : Profile V) (i : V) (z : Noise V) (σ : Spin V) : ℝ :=
  ∑ j, if h : j ≠ i then Real.sqrt (p.t * K i j) *
    z (Sum.inr ⟨s(i,j), by simpa [Sym2.mk_isDiag_iff] using Ne.symm h⟩) * sign (σ j)
    else 0

def factorTerm (p : Parameters) (K : Profile V) (i : V) {n : ℕ} (F : Test n)
    (φ : ℝ → ℝ → ℂ) (z : Noise V) (σ : ℕ → Spin V) : ℂ :=
  (↑(readOff F (weighted (K i) σ) - fullMean p K i F) : ℂ) *
    φ (Real.sqrt p.γ * z (Sum.inl i) * sign (σ 0 i))
      (sign (σ 0 i) * fieldAtSite p K i z (σ 0))

def factorCov (p : Parameters) (K : Profile V) (i : V) {n : ℕ} (F : Test n)
    (φ : ℝ → ℝ → ℂ) : ℂ :=
  ∫ z, ∫ σ, factorTerm p K i F φ z σ
    ∂(replicas ((profileKernel p K).realized z)).toMeasure ∂(iid (Features V)).toMeasure

def factorIntegrable (p : Parameters) (K : Profile V) (i : V) {n : ℕ} (F : Test n)
    (φ : ℝ → ℝ → ℂ) : Prop :=
  (∀ z, Integrable (factorTerm p K i F φ z)
    (replicas ((profileKernel p K).realized z)).toMeasure) ∧
  Integrable (fun z => ∫ σ, ‖factorTerm p K i F φ z σ‖
    ∂(replicas ((profileKernel p K).realized z)).toMeasure) (iid (Features V)).toMeasure

def tiltAt (p : Parameters) (K : Profile V) (i : V) (a : Noise (Outside i))
    (g : Outside i → ℝ) : Law (Spin (Outside i)) :=
  boltzmann fun τ => profileEnergy p (cavityProfile K i) a τ + incident p K i g τ

def branchTerm (p : Parameters) (K : Profile V) (i : V) {n : ℕ}
    (F : Test n) (ω : ℝ) (linear : Bool) (g : Outside i → ℝ)
    (τ : ℕ → Spin (Outside i)) : ℂ :=
    let Y := fun j => incident p K i g (τ j)
    let R := weighted (fun j : Outside i => K i j.val) τ
    let M := fun j => Real.exp (-2 * Y j)
    let T := if linear then (∑ j ∈ Finset.Ico 1 n, M j) - n * M n else 1
    (↑(readOff F R - fullMean p K i F) : ℂ) * phase ω (Y 0) * ↑T

def branchIntegrable (p : Parameters) (K : Profile V) (i : V) {n : ℕ}
    (F : Test n) (ω : ℝ) (linear : Bool) : Prop :=
  let Z := fun a g => (replicas (tiltAt p K i a g)).toMeasure
  let m := fun a g => ∫ τ, ‖branchTerm p K i F ω linear g τ‖ ∂Z a g
  (∀ a g, Integrable (branchTerm p K i F ω linear g) (Z a g)) ∧
    (∀ a, Integrable (m a) (iid (Outside i)).toMeasure) ∧
    Integrable (fun a => ∫ g, m a g ∂(iid (Outside i)).toMeasure)
      (iid (Features (Outside i))).toMeasure

def coefficient (p : Parameters) (K : Profile V) (i : V) {n : ℕ}
    (F : Test n) (ω : ℝ) (linear : Bool) : ℂ :=
  ∫ a, ∫ g, ∫ τ, branchTerm p K i F ω linear g τ
    ∂(replicas (tiltAt p K i a g)).toMeasure
    ∂(iid (Outside i)).toMeasure ∂(iid (Features (Outside i))).toMeasure

def lawMean {C : ℝ} (P : Law (Overlaps C)) {n : ℕ} (F : Test n) : ℝ :=
  ∫ R, readOff F (fun a b => (R a b).val) ∂P.toMeasure

def ggError {C : ℝ} (p : Parameters) (P : Law (Overlaps C))
    {n : ℕ} (F : Test n) (ω : ℝ) : ℂ :=
  ∫ R, (↑(readOff F (fun a b => (R a b).val) - lawMean P F) : ℂ) *
    (n * fourier p ω (R 0 n).val -
      ∑ j ∈ Finset.Ico 1 n, fourier p ω (R 0 j).val) ∂P.toMeasure

end Parisi.Local
