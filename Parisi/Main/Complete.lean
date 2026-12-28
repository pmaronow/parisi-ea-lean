module
public import Parisi.Packages.Interface
public import Parisi.Main.Assembly

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace Parisi.Main
open Parisi.Targets

structure PublicResults : Prop where
  r_cascade_unique : cascade_uniqueStatement
  r_recursion_unique : recursion_uniqueStatement
  r_minimizer_unique : minimizer_uniqueStatement
  r_directingLaw_unique : directingLaw_uniqueStatement
  r_periodic_exists : periodic_existsStatement
  r_periodic_isGibbs : periodic_isGibbsStatement
  r_periodic_windows : periodic_windowsStatement
  r_torus_global : torus_globalStatement
  r_torus_windows : torus_windowsStatement
  r_torus_neighborhood : torus_neighborhoodStatement
  r_conditional_windows : conditional_windowsStatement
  r_conditional_support : conditional_supportStatement
  r_variance_split : variance_splitStatement
  r_positive_bands : positive_bandsStatement
  r_pair_limits : pair_limitsStatement
  r_infinite_chi_lower : infinite_chi_lowerStatement
  r_torus_chi_density : torus_chi_densityStatement
  r_fixedPoint_unique : fixedPoint_uniqueStatement
  r_at_gt : at_gtStatement
  r_at_le : at_leStatement
  r_global_l2_all_sides : global_l2_all_sidesStatement
  r_correlation_length : correlation_lengthStatement

theorem public_of_outputs (o : Contracts.Outputs) : PublicResults := by
  have hcascade_unique : cascade_uniqueStatement :=
    o.outCascadeClassification.1
  have hrecursion_unique : recursion_uniqueStatement :=
    o.outFiniteRecursion.1
  have hminimizer_unique : minimizer_uniqueStatement :=
    o.outParisiMinimum.1
  have hdirectingLaw_unique : directingLaw_uniqueStatement :=
    o.outDirecting
  have hperiodic_exists : periodic_existsStatement :=
    o.outPeriodicCompactness.1
  have hperiodic_isGibbs : periodic_isGibbsStatement :=
    periodic_isGibbs_of_specification o.outPeriodicCompactness o.outGibbsSpecification
  have hfixedPoint_unique : fixedPoint_uniqueStatement :=
    o.outAtFixedPoint.1
  have htorus_neighborhood : torus_neighborhoodStatement :=
    o.outProfileLimit.1
  have htorus_windows : torus_windowsStatement :=
    torus_windows_of_coupling htorus_neighborhood o.outMixedPairs o.outWindowCoupling o.outWindowTransfer
  have htorus_global : torus_globalStatement :=
    torus_global_of_windows o.outUniformLimits o.outScales o.outWindowTransfer htorus_windows
  have hperiodic_windows : periodic_windowsStatement :=
    periodic_windows_of_torus o.outPeriodicApproximation htorus_windows
  have hconditional_windows : conditional_windowsStatement :=
    conditional_windows_of_moments hdirectingLaw_unique htorus_windows hperiodic_windows o.outQuenched
  have hconditional_support : conditional_supportStatement :=
    conditional_support_of_moments hcascade_unique hdirectingLaw_unique o.outSupport
  have hvariance_split : variance_splitStatement :=
    variance_split_of_four hcascade_unique o.outFourReplicas htorus_windows hperiodic_windows o.outVarianceSplit
  have hpositive_bands : positive_bandsStatement :=
    positive_bands_of_support hconditional_support hconditional_windows o.outBands
  have hpair_limits : pair_limitsStatement :=
    pair_limits_of_mixed htorus_neighborhood o.outMixedPairs hcascade_unique o.outFourReplicas o.outCorrelationAlgebra o.outPeriodicApproximation
  have hinfinite_chi_lower : infinite_chi_lowerStatement :=
    infinite_chi_lower_of_pairs hpair_limits o.outSusceptibility
  have htorus_chi_density : torus_chi_densityStatement :=
    torus_chi_density_of_pairs hpair_limits o.outSusceptibility
  have hcorrelation_length : correlation_lengthStatement :=
    correlation_length_of_pairs hpair_limits o.outLength
  have hat_gt : at_gtStatement :=
    at_gt_of_split o.outAtCriterion hcascade_unique o.outFourReplicas o.outScales hvariance_split
  have hat_le : at_leStatement :=
    at_le_of_windows o.outAtCriterion hcascade_unique htorus_neighborhood htorus_windows hperiodic_windows o.outDiracTests
  have hglobal_l2_all_sides : global_l2_all_sidesStatement :=
    global_l2_of_jensen hat_le o.outGlobalJensen
  exact {
    r_cascade_unique := hcascade_unique
    r_recursion_unique := hrecursion_unique
    r_minimizer_unique := hminimizer_unique
    r_directingLaw_unique := hdirectingLaw_unique
    r_periodic_exists := hperiodic_exists
    r_periodic_isGibbs := hperiodic_isGibbs
    r_periodic_windows := hperiodic_windows
    r_torus_global := htorus_global
    r_torus_windows := htorus_windows
    r_torus_neighborhood := htorus_neighborhood
    r_conditional_windows := hconditional_windows
    r_conditional_support := hconditional_support
    r_variance_split := hvariance_split
    r_positive_bands := hpositive_bands
    r_pair_limits := hpair_limits
    r_infinite_chi_lower := hinfinite_chi_lower
    r_torus_chi_density := htorus_chi_density
    r_fixedPoint_unique := hfixedPoint_unique
    r_at_gt := hat_gt
    r_at_le := hat_le
    r_global_l2_all_sides := hglobal_l2_all_sides
    r_correlation_length := hcorrelation_length
  }

theorem public_of_packages (H : Contracts.Inputs) : PublicResults :=
  public_of_outputs (Contracts.assemble_of_packages H)

theorem cascade_unique_of_packages (H : Contracts.Inputs) (ν : OrderLaw) :
    IsCascade ν (rpc ν) ∧ ∀ P, IsCascade ν P → P = rpc ν :=
  (public_of_packages H).r_cascade_unique ν

theorem recursion_unique_of_packages (H : Contracts.Inputs) (p : Parameters) :
    ExtendsRecursion p (phi p) ∧ (∀ F, ExtendsRecursion p F → F = phi p) ∧
    ∀ ν, Integrable (phi p ν) (gaussianReal 0 p.γ.toNNReal) :=
  (public_of_packages H).r_recursion_unique p

theorem minimizer_unique_of_packages (H : Contracts.Inputs) (p : Parameters) :
    Minimizes p (parisiMeasure p) ∧ ∀ ν, Minimizes p ν → ν = parisiMeasure p :=
  (public_of_packages H).r_minimizer_unique p

theorem directingLaw_unique_of_packages (H : Contracts.Inputs) (ν : OrderLaw) :
    PairMoments (rpc ν) (qLaw ν) ∧ (∀ Q, PairMoments (rpc ν) Q → Q = qLaw ν) ∧
    (∃ D : Law (Law Hilbert), Represents (rpc ν) D) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (D : Law (Law E)),
      Represents (rpc ν) D → directingPairs D = qLaw ν :=
  (public_of_packages H).r_directingLaw_unique ν

theorem periodic_exists_of_packages (H : Contracts.Inputs) (p : Parameters) (d : Dim) : Nonempty (Periodic p d) :=
  (public_of_packages H).r_periodic_exists p d

theorem periodic_isGibbs_of_packages (H : Contracts.Inputs) (p : Parameters) (d : Dim) (P : Periodic p d) :
    P.val.map Prod.fst = disorder p d (Lattice d) ∧
    ∀ᵐ z ∂P.val.toMeasure, IsGibbs p z :=
  (public_of_packages H).r_periodic_isGibbs p d P

theorem periodic_windows_of_packages (H : Contracts.Inputs) (p : Parameters) {k : ℕ} (hk : 0 < k)
    (P : ∀ d, Periodic p d) (A : ∀ d, Fin k → Window (Lattice d))
    (hA : Admissible (fun _ => latticeDist) A) :
    jointConvergence (fun d => infinite (P d)) A (rpc (parisiMeasure p)) :=
  (public_of_packages H).r_periodic_windows p hk P A hA

theorem torus_global_of_packages (H : Contracts.Inputs) (p : Parameters) (a : ℝ) (ha : 0 < a) (n : ℕ)
    (f : C(Block 1 n, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |average (finite p d L) (fun σ => f (block n (window (whole d L) σ))) -
        (∫ R, f (block n R) ∂(rpc (parisiMeasure p)).toMeasure)| ≤ ε :=
  (public_of_packages H).r_torus_global p a ha n f ε hε

theorem torus_windows_of_packages (H : Contracts.Inputs) (p : Parameters) {k : ℕ} (hk : 0 < k)
    (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d)))
    (hA : Admissible (fun _ => torusDist) A) :
    jointConvergence (fun d => finite p d (L d)) A (rpc (parisiMeasure p)) :=
  (public_of_packages H).r_torus_windows p hk L A hA

theorem torus_neighborhood_of_packages (H : Contracts.Inputs) (p : Parameters) (n : ℕ) (f : C(Block 1 n, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ (L : Side) (x : Torus d L),
      |average (finite p d L) (fun σ => f (block n (window (neighbors x) σ))) -
        (∫ R, f (block n R) ∂(rpc (parisiMeasure p)).toMeasure)| ≤ ε :=
  (public_of_packages H).r_torus_neighborhood p n f ε hε

theorem conditional_windows_of_packages (H : Contracts.Inputs) (p : Parameters) {k : ℕ} (hk : 0 < k) :
    AllWindows p k fun _ P A => ∀ f : C(Fin k → Law Signed, ℝ),
      Tendsto (fun d => ∫ G, f (fun i => conditional (A d i) G) ∂(P d).toMeasure)
        atTop (𝓝 (∫ Q, f Q ∂(diagLaw k (qLaw (parisiMeasure p))).toMeasure)) :=
  (public_of_packages H).r_conditional_windows p hk

theorem conditional_support_of_packages (H : Contracts.Inputs) (p : Parameters) :
    ∀ᵐ Q ∂(qLaw (parisiMeasure p)).toMeasure,
      Q.toMeasure.support = (onSigned (parisiMeasure p)).toMeasure.support :=
  (public_of_packages H).r_conditional_support p

theorem variance_split_of_packages (H : Contracts.Inputs) (p : Parameters) {k : ℕ} (hk : 0 < k) (f : C(Signed, ℝ)) :
    AllWindows p k fun _ P A => ∀ i,
      splitLimit P (fun d => A d i) f (varOf (onSigned (parisiMeasure p)) f) :=
  (public_of_packages H).r_variance_split p hk f

theorem positive_bands_of_packages (H : Contracts.Inputs) (p : Parameters) {r : ℕ} (I : Fin r → Set ℝ)
    (hI : ∀ j, IsOpen (I j) ∧ OrdConnected (I j) ∧
      0 < (parisiMeasure p).toMeasure {q | q.val ∈ I j}) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → AllWindows p k fun _ P A => ∀ i, ∀ᶠ d in atTop,
      1 - δ ≤ (P d).toMeasure.real
        {G | ∀ j, c < (conditional (A d i) G).toMeasure.real {x | x.val ∈ I j}} :=
  (public_of_packages H).r_positive_bands p I hI δ hδ

theorem pair_limits_of_packages (H : Contracts.Inputs) (p : Parameters) (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop,
      (∀ (P : Periodic p d) (x y : Lattice d), 1 ≤ latticeDist x y →
        (latticeDist x y : ℝ) ≤ scale d a → pairBound p (infinite P) x y ε) ∧
      (∀ (L : Side) (x y : Torus d L), 1 ≤ torusDist x y →
        (torusDist x y : ℝ) ≤ scale d a → pairBound p (finite p d L) x y ε) :=
  (public_of_packages H).r_pair_limits p a ha ε hε

theorem infinite_chi_lower_of_packages (H : Contracts.Inputs) (p : Parameters) (a : ℝ) (ha : 0 < a) (hv : 0 < variance p) :
    ∀ᶠ d in atTop, ∀ P : Periodic p d, ENNReal.ofReal (scale d a ^ d.val) ≤ latticeChi P :=
  (public_of_packages H).r_infinite_chi_lower p a ha hv

theorem torus_chi_density_of_packages (H : Contracts.Inputs) (p : Parameters) (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |torusChi p d L / (L.val : ℝ) ^ d.val - variance p / 3| ≤ ε :=
  (public_of_packages H).r_torus_chi_density p a ha ε hε

theorem fixedPoint_unique_of_packages (H : Contracts.Inputs) (p : Parameters) :
    IsFixed p (fixedPoint p) ∧ ∀ q, IsFixed p q → q = fixedPoint p :=
  (public_of_packages H).r_fixedPoint_unique p

theorem at_gt_of_packages (H : Contracts.Inputs) (p : Parameters) (h : 1 < atValue p) :
    0 < variance p ∧ 0 < variance p / 3 ∧ 0 < 2 * variance p / 3 ∧
    (∀ k : ℕ, 0 < k → AllWindows p k fun _ P A => ∀ i,
      splitLimit P (fun d => A d i) Subtype.val (variance p)) ∧
    ∀ (a : ℝ), 0 < a → ∀ L : Dim → Side, (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ scale d a) →
      splitLimit (fun d => finite p d (L d)) (fun d => whole d (L d))
        Subtype.val (variance p) :=
  (public_of_packages H).r_at_gt p h

theorem at_le_of_packages (H : Contracts.Inputs) (p : Parameters) (h : atValue p ≤ 1) :
    parisiMeasure p = diracProba (fixedPoint p) ∧ ∀ i j : ℕ, i ≠ j →
    (∀ k : ℕ, 0 < k → AllWindows p k fun _ P A => ∀ l,
      Tendsto (fun d => mse p (P d) (A d l) i j) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ (L : Side) (x : Torus d L),
      mse p (finite p d L) (neighbors x) i j ≤ ε :=
  (public_of_packages H).r_at_le p h

theorem global_l2_all_sides_of_packages (H : Contracts.Inputs) (p : Parameters) (h : atValue p ≤ 1)
    (i j : ℕ) (hij : i ≠ j) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ L : Side, mse p (finite p d L) (whole d L) i j ≤ ε :=
  (public_of_packages H).r_global_l2_all_sides p h i j hij ε hε

theorem correlation_length_of_packages (H : Contracts.Inputs) (p : Parameters) (hv : 0 < variance p) (P : ∀ d, Periodic p d) :
    ∀ a : ℝ, ∀ᶠ d in atTop, (a : WithTop ℝ) < logRatio (P d) :=
  (public_of_packages H).r_correlation_length p hv P

end Parisi.Main
