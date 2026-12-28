module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Contracts
open Parisi.Main

def SiteSwapStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (x y : Torus d L), torusDist x y = 1 →
    ∀ F : Spatial.Test d L, Spatial.First 4 F → Spatial.UnitTest F →
      |average (finite p d L) F - average (finite p d L) (Spatial.swapTest x y F)| ≤
        C / Real.sqrt d.val

def NeighborPairStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (x y : Torus d L), x ≠ y → ∀ c : Pattern,
      |mixed (finite p d L) x y c - neighborMixed p x y c| ≤ C / Real.sqrt d.val

def MixedPairsStatement : Prop :=
  ∀ p : Parameters,
    (∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop,
      ∀ (L : Side) (x y : Torus d L), Near torusDist (scale d a) x y → ∀ c,
        |mixed (finite p d L) x y c - neighborMixed p x x c| ≤ ε) ∧
    ∀ Λ : Law Arr, LocalLaw p Λ → MixedLaw p Λ

def WindowWeightsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L) (A : Window (Torus d L)),
    let w := weightDiff A x
    (∑ y, w y) = 0 ∧ (∑ y, |w y|) ≤ 2 ∧
      (∑ y, (w y)^2) ≤ 1 / (A.val.card : ℝ) + 1 / (2 * d.val : ℝ) ∧
    ∀ (p : Parameters) (m ε : ℝ), m ≤ 1 → 0 ≤ ε →
      (∀ y z, w y ≠ 0 → w z ≠ 0 → y ≠ z → |mixed (finite p d L) y z .same - m| ≤ ε) →
      centerError p A x 0 1 ≤ (1-m) * (1 / (A.val.card : ℝ) + 1 / (2 * d.val : ℝ)) + 4*ε

def WindowCouplingStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), MixedLaw p Λ →
    ∀ {k : ℕ}, 0 < k → ∀ (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d))),
      Admissible (fun _ => torusDist) A → CloseWindows p L A

def WindowTransferStatement : Prop :=
  (∀ (p : Parameters) (Λ : Law Arr), LocalLaw p Λ →
    ∀ {k : ℕ} (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d))),
      CloseWindows p L A → jointConvergence (fun d => finite p d (L d)) A Λ) ∧
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (A : ∀ d, Window (S d)) (Λ : Law Arr),
    jointConvergence P (fun d (_ : Fin 1) => A d) Λ →
    ∀ n (f : C(Block 1 n, ℝ)),
      Tendsto (fun d => average (P d) (fun σ => f (block n (window (A d) σ))))
        atTop (𝓝 (∫ R, f (block n R) ∂Λ.toMeasure))

def PeriodicCompactnessStatement : Prop :=
  Targets.periodic_existsStatement ∧ ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    P.val.map Prod.fst = disorder p d (Lattice d)

def GibbsSpecificationStatement : Prop :=
  (∀ (p : Parameters) (d : Dim) (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B),
    Disjoint A B →
    Continuous (DLRResidual p A s (cylinder B t)) ∧
    ∀ᶠ L : Side in atTop,
      ∀ᵐ z ∂(periodicLaw p d L).toMeasure, DLRResidual p A s (cylinder B t) z = 0) ∧
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d), ∀ᵐ z ∂P.val.toMeasure, IsGibbs p z

def PeriodicApproximationStatement : Prop :=
  (∀ (p : Parameters) (Λ : Law Arr), TorusWindows p Λ →
    ∀ {k : ℕ}, 0 < k → ∀ (P : ∀ d, Periodic p d) (A : ∀ d, Fin k → Window (Lattice d)),
      Admissible (fun _ => latticeDist) A →
        jointConvergence (fun d => infinite (P d)) A Λ) ∧
  ∀ (p : Parameters) (a ε : ℝ) (d : Dim),
    FinitePairControl p a ε d → InfinitePairControl p a ε d

def QuenchedStatement : Prop :=
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (Λ : Law Arr) (Q : Law (Law Signed)),
    PairMoments Λ Q → jointConvergence P A Λ → Quenched P A Q

def FourReplicasStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ →
    FourMoments ν Λ ∧ pairMoment Λ .same = moment ν 2 ∧
    pairMoment Λ .share = (moment ν 2 + moment ν 1 ^ 2) / 2 ∧
    pairMoment Λ .separate = (moment ν 2 + 2 * moment ν 1 ^ 2) / 3 ∧
    varOf (onSigned ν) Subtype.val = moment ν 2 - moment ν 1 ^ 2

def VarianceSplitStatement : Prop :=
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (ν : OrderLaw) (Λ : Law Arr),
    FourMoments ν Λ → jointConvergence P A Λ →
      ∀ (f : C(Signed, ℝ)) (i : Fin k), splitLimit P (fun d => A d i) f (varOf (onSigned ν) f)

def SupportStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr) (Q : Law (Law Signed)),
    IsCascade ν Λ → PairMoments Λ Q → QSupport ν Q

def BandsStatement : Prop :=
  ∀ (ν : OrderLaw) (Q : Law (Law Signed)), QSupport ν Q →
    ∀ {r : ℕ} (I : Fin r → Set ℝ), (∀ j, IsOpen (I j) ∧ OrdConnected (I j) ∧
      0 < ν.toMeasure {q | q.val ∈ I j}) → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧
    ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
      (k : ℕ) (A : ∀ d, Fin k → Window (S d)), Quenched P A Q → ∀ i, ∀ᶠ d in atTop,
        1 - δ ≤ (P d).toMeasure.real
          {G | ∀ j, c < (conditional (A d i) G).toMeasure.real {x | x.val ∈ I j}}

def CorrelationAlgebraStatement : Prop :=
  ∀ (V : Type) [Countable V] (P : Ensemble V) (x y : V),
    (∫ G, twoPoint G x y ^ 2 ∂P.toMeasure) = mixed P x y .same ∧
    corrSq P x y = mixed P x y .same - 2 * mixed P x y .share + mixed P x y .separate ∧
    corrSq P x y ∈ Icc (0 : ℝ) 1

def SusceptibilityStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), 0 < a →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ d : Dim in atTop, FinitePairControl p (a+1) (ε/2) d →
      ∀ L : Side, (L.val : ℝ) ≤ scale d a →
        |torusChi p d L / (L.val : ℝ)^d.val - variance p / 3| ≤ ε) ∧
    (0 < variance p → ∀ᶠ d : Dim in atTop,
      InfinitePairControl p (a+1) (variance p/6) d →
        ∀ P : Periodic p d, ENNReal.ofReal (scale d a ^ d.val) ≤ latticeChi P)

def LengthStatement : Prop :=
  ∀ (p : Parameters), 0 < variance p → ∀ a : ℝ, 0 < a → ∀ᶠ d in atTop,
    InfinitePairControl p a (variance p/12) d →
      ∀ P : Periodic p d, (scale d a : ℝ) < ((xi P).map Nat.cast : WithTop ℝ) ∧
        (a : WithTop ℝ) < logRatio P

def DiracTestsStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), IsCascade (diracProba (fixedPoint p)) Λ →
  ∀ i j, i ≠ j →
    (∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
      (k : ℕ) (A : ∀ d, Fin k → Window (S d)), jointConvergence P A Λ →
        ∀ l, Tendsto (fun d => mse p (P d) (A d l) i j) atTop (𝓝 0)) ∧
    (LocalLaw p Λ → ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop,
      ∀ (L : Side) (x : Torus d L), mse p (finite p d L) (neighbors x) i j ≤ ε)

def GlobalJensenStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i j : ℕ),
    (∀ σ, (window (whole d L) σ i j).val =
      mean fun x => (window (neighbors x) σ i j).val) ∧
    ∀ b : ℝ, (∀ x : Torus d L, mse p (finite p d L) (neighbors x) i j ≤ b) →
      mse p (finite p d L) (whole d L) i j ≤ b

end Parisi.Contracts
