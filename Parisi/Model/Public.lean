module
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace Parisi

structure Parameters where
  t : ℝ
  γ : ℝ
  ht : 0 < t
  hγ : 0 < γ

abbrev Dim := ℕ+

abbrev Side := {L : ℕ // 3 ≤ L}

abbrev Axis (d : Dim) := Fin d.val

instance sideNeZero (L : Side) : NeZero L.val :=
  ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) L.property)⟩

abbrev Torus (d : Dim) (L : Side) := Axis d → ZMod L.val

abbrev Lattice (d : Dim) := Axis d → ℤ

abbrev Spin (V : Type) := V → Bool

abbrev Window (V : Type) := {A : Finset V // A.Nonempty}

abbrev Law (X : Type) [MeasurableSpace X] := ProbabilityMeasure X

abbrev Ensemble (V : Type) := Law (Law (Spin V))

abbrev Box (C : ℝ) := Icc (-C) C

abbrev Signed := Box 1

abbrev UnitQ := Icc (0 : ℝ) 1

abbrev OrderLaw := Law UnitQ

abbrev Overlaps (C : ℝ) := ℕ → ℕ → Box C

abbrev Block (C : ℝ) (n : ℕ) := Fin n → Fin n → Box C

abbrev Arr := Overlaps 1

variable {V X : Type} {d : Dim} {L : Side} {k : ℕ}

def axis {R : Type} [Zero R] [One R] (i : Axis d) : Axis d → R :=
  fun j => if j = i then 1 else 0

def torusDist (x y : Torus d L) : ℕ :=
  ∑ i, min (x i - y i).val (y i - x i).val

def latticeDist (x y : Lattice d) : ℕ := ∑ i, (x i - y i).natAbs

def logScale (d : Dim) : ℝ := Real.rpow (Real.log d.val) (21 / 20 : ℝ)

def scale (d : Dim) (a : ℝ) : ℝ := Real.exp (a * logScale d)

def Admissible {S : Dim → Type} (dist : ∀ d, S d → S d → ℕ)
    (A : ∀ d, Fin k → Window (S d)) : Prop :=
  (∀ N : ℕ, ∀ᶠ d in atTop, ∀ i, N ≤ (A d i).val.card) ∧
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ d in atTop, ∀ i j, ∀ x ∈ (A d i).val, ∀ y ∈ (A d j).val,
    (dist d x y : ℝ) ≤ scale d b

def sign (s : Bool) : ℝ := if s then 1 else -1

abbrev Disorder (d : Dim) (V : Type) := V → Option (Axis d) → ℝ

def standard : Measure ℝ := gaussianReal 0 1

def disorder (p : Parameters) (d : Dim) (V : Type) : Law (Disorder d V) :=
  (Measure.infinitePi fun _ : V => Measure.infinitePi fun j : Option (Axis d) =>
    gaussianReal 0 (match j with
    | none => p.γ.toNNReal
    | some _ => 1)).toProbabilityMeasure

def coupling (p : Parameters) (d : Dim) : ℝ := Real.sqrt (p.t / (2 * d.val))

def energy (p : Parameters) (ω : Disorder d (Torus d L)) (σ : Spin (Torus d L)) : ℝ :=
  ∑ x, (ω x none * sign (σ x) + coupling p d *
    ∑ i, ω x (some i) * sign (σ x) * sign (σ (x + axis i)))

def boltzmann [Fintype X] [Nonempty X] [MeasurableSpace X] (H : X → ℝ) : Law X :=
  (PMF.ofFintype (fun x => ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y))) (by
    have h : 0 < ∑ y, Real.exp (H y) := Finset.sum_pos
      (fun y _ => Real.exp_pos _) Finset.univ_nonempty
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (div_pos (Real.exp_pos _) h).le),
      ← Finset.sum_div, div_self h.ne', ENNReal.ofReal_one])).toMeasure.toProbabilityMeasure

def gibbs (p : Parameters) (ω : Disorder d (Torus d L)) : Law (Spin (Torus d L)) :=
  boltzmann (energy p ω)

def finite (p : Parameters) (d : Dim) (L : Side) : Ensemble (Torus d L) :=
  (disorder p d (Torus d L)).map (gibbs p)

def reduceSide (L : Side) (x : Lattice d) : Torus d L := fun i => (x i : ZMod L.val)

abbrev Joint (d : Dim) := Disorder d (Lattice d) × Law (Spin (Lattice d))

def periodicLaw (p : Parameters) (d : Dim) (L : Side) : Law (Joint d) :=
  (disorder p d (Torus d L)).map fun ω =>
    (ω ∘ reduceSide L, (gibbs p ω).map fun σ => σ ∘ reduceSide L)

def IsPeriodicLimit (p : Parameters) (d : Dim) (P : Law (Joint d)) : Prop :=
  ∃ L : ℕ → Side, StrictMono L ∧ ∀ f : BoundedContinuousFunction (Joint d) ℝ,
    Tendsto (fun n => ∫ z, f z ∂(periodicLaw p d (L n)).toMeasure) atTop
      (𝓝 (∫ z, f z ∂P.toMeasure))

abbrev Periodic (p : Parameters) (d : Dim) := {P // IsPeriodicLimit p d P}

def infinite {p : Parameters} (P : Periodic p d) : Ensemble (Lattice d) :=
  P.val.map Prod.snd

def localEnergy (p : Parameters) (ω : Disorder d (Lattice d)) (A : Finset (Lattice d))
    (σ : Spin (Lattice d)) : ℝ :=
  ∑ x ∈ A, (ω x none * sign (σ x) + coupling p d * ∑ i : Axis d,
    (ω x (some i) * sign (σ x) * sign (σ (x + axis i)) +
      if x - axis i ∈ A then 0
      else ω (x - axis i) (some i) * sign (σ (x - axis i)) * sign (σ x)))

def specification (p : Parameters) (ω : Disorder d (Lattice d)) (A : Finset (Lattice d))
    (σ : Spin (Lattice d)) (s : Spin A) : ℝ :=
  let w := fun u : Spin A => Real.exp (localEnergy p ω A
    (fun x => if h : x ∈ A then u ⟨x,h⟩ else σ x))
  w s / ∑ u, w u

def IsGibbs (p : Parameters) (z : Joint d) : Prop :=
  ∀ (A : Finset (Lattice d)) (s : Spin A) (D : Set (Spin (Lattice d))),
    MeasurableSet D → (∀ σ τ, (∀ x ∉ A, σ x = τ x) → (σ ∈ D ↔ τ ∈ D)) →
    z.2.toMeasure.real ({σ | ∀ x : A, σ x = s x} ∩ D) =
      ∫ σ in D, specification p z.1 A σ s ∂z.2.toMeasure

def replicas [MeasurableSpace X] (G : Law X) : Law (ℕ → X) :=
  (Measure.infinitePi fun _ : ℕ => G.toMeasure).toProbabilityMeasure

def average (P : Ensemble V) (F : (ℕ → Spin V) → ℝ) : ℝ :=
  ∫ G, ∫ σ, F σ ∂(replicas G).toMeasure ∂P.toMeasure

def diagLaw [MeasurableSpace X] (k : ℕ) (P : Law X) : Law (Fin k → X) :=
  P.map fun x _ => x

def signed (x : ℝ) : Signed := projIcc (-1) 1 (neg_nonpos.mpr zero_le_one |>.trans zero_le_one) x

def window (A : Window V) (σ : ℕ → Spin V) (i j : ℕ) : Signed :=
  signed ((∑ x ∈ A.val, sign (σ i x) * sign (σ j x)) / A.val.card)

def whole (d : Dim) (L : Side) : Window (Torus d L) := ⟨Finset.univ, Finset.univ_nonempty⟩

def neighbors (x : Torus d L) : Window (Torus d L) :=
  ⟨(Finset.univ.image fun i : Axis d => x + axis i) ∪
    (Finset.univ.image fun i : Axis d => x - axis i), by
      let i : Axis d := ⟨0,d.property⟩
      exact ⟨x + axis i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩

def block {C : ℝ} (n : ℕ) (R : Overlaps C) : Block C n :=
  fun i j => R i.val j.val

def jointConvergence {S : Dim → Type} (P : ∀ d, Ensemble (S d))
    (A : ∀ d, Fin k → Window (S d)) (Λ : Law Arr) : Prop :=
  ∀ f : C(Fin k → Arr, ℝ),
    Tendsto (fun d => average (P d) fun σ => f fun i => window (A d i) σ) atTop
      (𝓝 (∫ R, f R ∂(diagLaw k Λ).toMeasure))

def AllWindows (p : Parameters) (k : ℕ)
    (U : ∀ (S : Dim → Type), (∀ d, Ensemble (S d)) → (∀ d, Fin k → Window (S d)) → Prop) : Prop :=
  (∀ (P : ∀ d, Periodic p d) (A : ∀ d, Fin k → Window (Lattice d)),
    Admissible (fun _ => latticeDist) A → U Lattice (fun d => infinite (P d)) A) ∧
  (∀ (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d))),
    Admissible (fun _ => torusDist) A → U (fun d => Torus d (L d)) (fun d => finite p d (L d)) A)

def Gram {C : ℝ} (R : Overlaps C) : Prop :=
  (∀ i j, R i j = R j i) ∧
  ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val

def GramLaw {C : ℝ} (P : Law (Overlaps C)) : Prop :=
  (∀ᵐ R ∂P.toMeasure, Gram R) ∧
  ∀ e : Equiv.Perm ℕ, P.map (fun R i j => R (e i) (e j)) = P

def GG (P : Law Arr) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (F : C(Block 1 n, ℝ)) (f : C(Signed, ℝ)),
    n * (∫ R, F (block n R) * f (R 0 n) ∂P.toMeasure) =
      (∫ R, F (block n R) ∂P.toMeasure) * (∫ R, f (R 0 1) ∂P.toMeasure) +
      ∑ i ∈ Finset.Ico 1 n, ∫ R, F (block n R) * f (R 0 i) ∂P.toMeasure

def embed (q : UnitQ) : Signed := ⟨q, (neg_nonpos.mpr zero_le_one).trans q.property.1, q.property.2⟩

def onSigned (ν : OrderLaw) : Law Signed := ν.map embed

def IsCascade (ν : OrderLaw) (P : Law Arr) : Prop :=
  GramLaw P ∧ (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) ∧ GG P ∧
  P.map (fun R => R 0 1) = onSigned ν

def rpc (ν : OrderLaw) : Law Arr :=
  haveI : Nonempty (Law Arr) := ⟨diracProba (fun _ _ => signed 0)⟩
  Classical.epsilon (IsCascade ν)

def smooth (θ s : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  if θ = 0 then ∫ z, f (h + Real.sqrt s * z) ∂standard
  else Real.log (∫ z, Real.exp (θ * f (h + Real.sqrt s * z)) ∂standard) / θ

def gridPhi (p : Parameters) (ν : OrderLaw) (grid : List UnitQ) : ℝ → ℝ :=
  let step := fun (q : UnitQ) (z : ℝ × (ℝ → ℝ)) =>
    (q.val, smooth (ν.toMeasure.real (Iic q)) (p.t * (z.1 - q.val)) z.2)
  let z := grid.foldr step (1, fun x => Real.log (2 * Real.cosh x))
  smooth 0 (p.t * z.1) z.2

def ExtendsRecursion (p : Parameters) (F : OrderLaw → ℝ → ℝ) : Prop :=
  (∀ h, Continuous (fun ν => F ν h)) ∧
  ∀ (ν : OrderLaw) (grid : List UnitQ), grid.Pairwise (· < ·) →
    (∀ᵐ q ∂ν.toMeasure, q ∈ grid) → F ν = gridPhi p ν grid

def phi (p : Parameters) : OrderLaw → ℝ → ℝ := Classical.epsilon (ExtendsRecursion p)

def moment (ν : OrderLaw) (j : ℕ) : ℝ := ∫ q, q.val ^ j ∂ν.toMeasure

def functional (p : Parameters) (ν : OrderLaw) : ℝ :=
  (∫ h, phi p ν h ∂gaussianReal 0 p.γ.toNNReal) - p.t / 4 * (1 - moment ν 2)

def Minimizes (p : Parameters) (ν : OrderLaw) : Prop := ∀ η, functional p ν ≤ functional p η

def parisiMeasure (p : Parameters) : OrderLaw :=
  haveI : Nonempty OrderLaw := ⟨diracProba ⟨0, le_rfl, zero_le_one⟩⟩
  Classical.epsilon (Minimizes p)

def variance (p : Parameters) : ℝ :=
  moment (parisiMeasure p) 2 - moment (parisiMeasure p) 1 ^ 2

def PairMoments (P : Law Arr) (Q : Law (Law Signed)) : Prop :=
  ∀ (n : ℕ) (f : Fin n → C(Signed, ℝ)),
    (∫ ν, ∏ j, ∫ x, f j x ∂ν.toMeasure ∂Q.toMeasure) =
    ∫ R, ∏ j, f j (R (2 * j.val) (2 * j.val + 1)) ∂P.toMeasure

def qLaw (ν : OrderLaw) : Law (Law Signed) :=
  haveI : Nonempty (Law (Law Signed)) := ⟨diracProba (diracProba (signed 0))⟩
  Classical.epsilon (PairMoments (rpc ν))

abbrev Hilbert := lp (fun _ : ℕ => ℝ) 2

instance hilbertMeasurable : MeasurableSpace Hilbert := borel Hilbert

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

def Represents (P : Law Arr) (D : Law (Law E)) : Prop :=
  (∀ᵐ G ∂D.toMeasure, ∀ᵐ v ∂G.toMeasure, ‖v‖ ≤ 1) ∧
  (D.toMeasure.bind fun G => (replicas G).toMeasure.map
    (fun v i j => if i = j then (1 : ℝ) else ⟪v i, v j⟫)) =
  P.toMeasure.map (fun R i j => (R i j).val)

def directingPairs (D : Law (Law E)) : Law (Law Signed) :=
  D.map fun G => (replicas G).map fun v => signed ⟪v 0, v 1⟫
end

def conditional (A : Window V) (G : Law (Spin V)) : Law Signed :=
  (replicas G).map fun σ => window A σ 0 1

def varOf [MeasurableSpace X] (P : Law X) (f : X → ℝ) : ℝ :=
  (∫ x, (f x)^2 ∂P.toMeasure) - (∫ x, f x ∂P.toMeasure)^2

def splitLimit {S : Dim → Type} (P : ∀ d, Ensemble (S d)) (A : ∀ d, Window (S d))
    (f : Signed → ℝ) (w : ℝ) : Prop :=
  Tendsto (fun d => varOf (P d) fun G => ∫ x, f x ∂(conditional (A d) G).toMeasure)
    atTop (𝓝 (w / 3)) ∧
  Tendsto (fun d => ∫ G, varOf (conditional (A d) G) f ∂(P d).toMeasure)
    atTop (𝓝 (2 * w / 3))

def twoPoint (G : Law (Spin V)) (x y : V) : ℝ :=
  ∫ σ, sign (σ x) * sign (σ y) ∂G.toMeasure

def truncated (G : Law (Spin V)) (x y : V) : ℝ :=
  twoPoint G x y - (∫ σ, sign (σ x) ∂G.toMeasure) * (∫ σ, sign (σ y) ∂G.toMeasure)

def corrSq (P : Ensemble V) (x y : V) : ℝ :=
  ∫ G, truncated G x y ^ 2 ∂P.toMeasure

def pairBound (p : Parameters) (P : Ensemble V) (x y : V) (ε : ℝ) : Prop :=
  |(∫ G, twoPoint G x y ^ 2 ∂P.toMeasure) - moment (parisiMeasure p) 2| ≤ ε ∧
  |corrSq P x y - variance p / 3| ≤ ε

def torusChi (p : Parameters) (d : Dim) (L : Side) : ℝ :=
  ∑ z, corrSq (finite p d L) 0 z

def latticeChi {p : Parameters} (P : Periodic p d) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (corrSq (infinite P) 0 z)

def xi {p : Parameters} (P : Periodic p d) : WithTop ℕ :=
  sInf {r | ∃ z : Lattice d, 0 < latticeDist 0 z ∧
    corrSq (infinite P) 0 z ≤ variance p / 6 ∧ r = (latticeDist 0 z : WithTop ℕ)}

def logRatio {p : Parameters} (P : Periodic p d) : WithTop ℝ :=
  WithTop.map (fun n : ℕ => Real.log n / logScale d) (xi P)

def fieldAt (p : Parameters) (q : UnitQ) (z : ℝ) : ℝ := Real.sqrt (p.γ + p.t * q.val) * z

def IsFixed (p : Parameters) (q : UnitQ) : Prop :=
  q.val ∈ Ioo (0 : ℝ) 1 ∧ q.val = ∫ z, Real.tanh (fieldAt p q z) ^ 2 ∂standard

def fixedPoint (p : Parameters) : UnitQ := Classical.epsilon (IsFixed p)

def atValue (p : Parameters) : ℝ :=
  p.t * ∫ z, (Real.cosh (fieldAt p (fixedPoint p) z))⁻¹ ^ 4 ∂standard

def mse (p : Parameters) (P : Ensemble V) (A : Window V) (i j : ℕ) : ℝ :=
  average P fun σ => ((window A σ i j).val - (fixedPoint p).val) ^ 2

end Parisi
