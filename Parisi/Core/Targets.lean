module
public import Parisi.Model.Public

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace Parisi.Targets

def cascade_uniqueStatement : Prop :=
  ∀ (ν : OrderLaw),
    IsCascade ν (rpc ν) ∧ ∀ P, IsCascade ν P → P = rpc ν

def recursion_uniqueStatement : Prop :=
  ∀ (p : Parameters),
    ExtendsRecursion p (phi p) ∧ (∀ F, ExtendsRecursion p F → F = phi p) ∧
    ∀ ν, Integrable (phi p ν) (gaussianReal 0 p.γ.toNNReal)

def minimizer_uniqueStatement : Prop :=
  ∀ (p : Parameters),
    Minimizes p (parisiMeasure p) ∧ ∀ ν, Minimizes p ν → ν = parisiMeasure p

def directingLaw_uniqueStatement : Prop :=
  ∀ (ν : OrderLaw),
    PairMoments (rpc ν) (qLaw ν) ∧ (∀ Q, PairMoments (rpc ν) Q → Q = qLaw ν) ∧
    (∃ D : Law (Law Hilbert), Represents (rpc ν) D) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (D : Law (Law E)),
      Represents (rpc ν) D → directingPairs D = qLaw ν

def periodic_existsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim),
    Nonempty (Periodic p d)

def periodic_isGibbsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    P.val.map Prod.fst = disorder p d (Lattice d) ∧
    ∀ᵐ z ∂P.val.toMeasure, IsGibbs p z

def periodic_windowsStatement : Prop :=
  ∀ (p : Parameters) {k : ℕ} (_hk : 0 < k)
    (P : ∀ d, Periodic p d) (A : ∀ d, Fin k → Window (Lattice d))
    (_hA : Admissible (fun _ => latticeDist) A),
    jointConvergence (fun d => infinite (P d)) A (rpc (parisiMeasure p))

def torus_globalStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (_ha : 0 < a) (n : ℕ)
    (f : C(Block 1 n, ℝ)) (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |average (finite p d L) (fun σ => f (block n (window (whole d L) σ))) -
        (∫ R, f (block n R) ∂(rpc (parisiMeasure p)).toMeasure)| ≤ ε

def torus_windowsStatement : Prop :=
  ∀ (p : Parameters) {k : ℕ} (_hk : 0 < k)
    (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d)))
    (_hA : Admissible (fun _ => torusDist) A),
    jointConvergence (fun d => finite p d (L d)) A (rpc (parisiMeasure p))

def torus_neighborhoodStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ) (f : C(Block 1 n, ℝ))
    (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ d in atTop, ∀ (L : Side) (x : Torus d L),
      |average (finite p d L) (fun σ => f (block n (window (neighbors x) σ))) -
        (∫ R, f (block n R) ∂(rpc (parisiMeasure p)).toMeasure)| ≤ ε

def conditional_windowsStatement : Prop :=
  ∀ (p : Parameters) {k : ℕ} (_hk : 0 < k),
    AllWindows p k fun _ P A => ∀ f : C(Fin k → Law Signed, ℝ),
      Tendsto (fun d => ∫ G, f (fun i => conditional (A d i) G) ∂(P d).toMeasure)
        atTop (𝓝 (∫ Q, f Q ∂(diagLaw k (qLaw (parisiMeasure p))).toMeasure))

def conditional_supportStatement : Prop :=
  ∀ (p : Parameters),
    ∀ᵐ Q ∂(qLaw (parisiMeasure p)).toMeasure,
      Q.toMeasure.support = (onSigned (parisiMeasure p)).toMeasure.support

def variance_splitStatement : Prop :=
  ∀ (p : Parameters) {k : ℕ} (_hk : 0 < k) (f : C(Signed, ℝ)),
    AllWindows p k fun _ P A => ∀ i,
      splitLimit P (fun d => A d i) f (varOf (onSigned (parisiMeasure p)) f)

def positive_bandsStatement : Prop :=
  ∀ (p : Parameters) {r : ℕ} (I : Fin r → Set ℝ)
    (_hI : ∀ j, IsOpen (I j) ∧ OrdConnected (I j) ∧
      0 < (parisiMeasure p).toMeasure {q | q.val ∈ I j}) (δ : ℝ) (_hδ : 0 < δ),
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → AllWindows p k fun _ P A => ∀ i, ∀ᶠ d in atTop,
      1 - δ ≤ (P d).toMeasure.real
        {G | ∀ j, c < (conditional (A d i) G).toMeasure.real {x | x.val ∈ I j}}

def pair_limitsStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (_ha : 0 < a) (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ d in atTop,
      (∀ (P : Periodic p d) (x y : Lattice d), 1 ≤ latticeDist x y →
        (latticeDist x y : ℝ) ≤ scale d a → pairBound p (infinite P) x y ε) ∧
      (∀ (L : Side) (x y : Torus d L), 1 ≤ torusDist x y →
        (torusDist x y : ℝ) ≤ scale d a → pairBound p (finite p d L) x y ε)

def infinite_chi_lowerStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (_ha : 0 < a) (_hv : 0 < variance p),
    ∀ᶠ d in atTop, ∀ P : Periodic p d, ENNReal.ofReal (scale d a ^ d.val) ≤ latticeChi P

def torus_chi_densityStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ) (_ha : 0 < a) (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |torusChi p d L / (L.val : ℝ) ^ d.val - variance p / 3| ≤ ε

def fixedPoint_uniqueStatement : Prop :=
  ∀ (p : Parameters),
    IsFixed p (fixedPoint p) ∧ ∀ q, IsFixed p q → q = fixedPoint p

def at_gtStatement : Prop :=
  ∀ (p : Parameters) (_h : 1 < atValue p),
    0 < variance p ∧ 0 < variance p / 3 ∧ 0 < 2 * variance p / 3 ∧
    (∀ k : ℕ, 0 < k → AllWindows p k fun _ P A => ∀ i,
      splitLimit P (fun d => A d i) Subtype.val (variance p)) ∧
    ∀ (a : ℝ), 0 < a → ∀ L : Dim → Side, (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ scale d a) →
      splitLimit (fun d => finite p d (L d)) (fun d => whole d (L d))
        Subtype.val (variance p)

def at_leStatement : Prop :=
  ∀ (p : Parameters) (_h : atValue p ≤ 1),
    parisiMeasure p = diracProba (fixedPoint p) ∧ ∀ i j : ℕ, i ≠ j →
    (∀ k : ℕ, 0 < k → AllWindows p k fun _ P A => ∀ l,
      Tendsto (fun d => mse p (P d) (A d l) i j) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ (L : Side) (x : Torus d L),
      mse p (finite p d L) (neighbors x) i j ≤ ε

def global_l2_all_sidesStatement : Prop :=
  ∀ (p : Parameters) (_h : atValue p ≤ 1)
    (i j : ℕ) (_hij : i ≠ j) (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ d in atTop, ∀ L : Side, mse p (finite p d L) (whole d L) i j ≤ ε

def correlation_lengthStatement : Prop :=
  ∀ (p : Parameters) (_hv : 0 < variance p) (P : ∀ d, Periodic p d),
    ∀ a : ℝ, ∀ᶠ d in atTop, (a : WithTop ℝ) < logRatio (P d)

end Parisi.Targets
