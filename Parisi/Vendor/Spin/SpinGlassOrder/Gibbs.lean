-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Model
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Kernel.Disintegration.Basic
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal ProbabilityTheory Topology

noncomputable section

def windowCube (d m : ℕ) : Finset (Lattice d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))

@[simp] theorem zero_mem_windowCube (d m : ℕ) : (0 : Lattice d) ∈ windowCube d m := by
  simp [windowCube, Fintype.mem_piFinset]

def windowOverlapVariance {d : ℕ} (L : JointLaw d) (W : Finset (Lattice d)) : ℝ :=
  replicaExpectation L (fun _ (σ : Fin 2 → Config (Lattice d)) =>
    (windowOverlap W (σ 0) (σ 1)) ^ 2) -
  (replicaExpectation L (fun _ (σ : Fin 2 → Config (Lattice d)) =>
    windowOverlap W (σ 0) (σ 1))) ^ 2

def connectedWindowAverage {d : ℕ} (L : JointLaw d) (W : Finset (Lattice d)) : ℝ :=
  (∑ x ∈ W, ∑ y ∈ W, connectedCorrelation L (y - x)) / (W.card : ℝ) ^ 2

def gibbsUpdate {α : Type} (Λ : Finset α) (ω : Disorder α) (ζ : Config α) : State α :=
  let weighted (s : Config Λ) : FiniteMeasure (Config α) :=
    Real.toNNReal (Real.exp (localExponent Λ ω (resample Λ s ζ))) •
      ⟨Measure.dirac (resample Λ s ζ), inferInstance⟩
  (∑ s, weighted s).normalize

structure GibbsSpecificationClaim (d : ℕ) : Prop where
  jointlyMeasurable : ∀ Λ : Finset (Lattice d),
    Measurable (fun x : {x : Disorder (Lattice d) × Config (Lattice d) // HasSummableRows x.1} =>
      gibbsUpdate Λ x.1.1 x.1.2)
  quasilocal : ∀ ω : Disorder (Lattice d), HasSummableRows ω →
    ∀ Λ : Finset (Lattice d), Continuous (gibbsUpdate Λ ω)
  consistent : ∀ ω : Disorder (Lattice d), HasSummableRows ω →
    ∀ (Λ Λ' : Finset (Lattice d)), Λ ⊆ Λ' → ∀ ζ,
      (gibbsUpdate Λ' ω ζ : Measure (Config (Lattice d))).bind
        (fun σ => (gibbsUpdate Λ ω σ : Measure (Config (Lattice d)))) =
        (gibbsUpdate Λ' ω ζ : Measure (Config (Lattice d)))
  graphMeasurable : MeasurableSet {x : DisorderState d | IsGibbs x.1 x.2}
  compactFibers : ∀ ω : Disorder (Lattice d), HasSummableRows ω →
    (Set.Nonempty {Γ : State (Lattice d) | IsGibbs ω Γ}) ∧
      IsCompact {Γ : State (Lattice d) | IsGibbs ω Γ}
  exhaustion : ∀ ω : Disorder (Lattice d), HasSummableRows ω →
    ∀ (ζ : ℕ → Config (Lattice d)) (j : ℕ → ℕ) (Γ : State (Lattice d)), StrictMono j →
      Tendsto (fun n => gibbsUpdate (windowCube d (j n)) ω (ζ (j n))) atTop (𝓝 Γ) →
      IsGibbs ω Γ

def AbsoluteRowsClaim {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) : Prop :=
  MeasurableSet {ω : Disorder (Lattice d) | HasSummableRows ω} ∧
    ∀ᵐ ω ∂disorderLaw K t γ, HasSummableRows ω

def shiftDisorder {d : ℕ} (z : Lattice d) (ω : Disorder (Lattice d)) :
    Disorder (Lattice d) :=
  fun
  | Sum.inl e => bondValue ω (Sym2.map (fun x => x + z) e.val)
  | Sum.inr x => fieldValue ω (x + z)

def shiftJoint {d : ℕ} (z : Lattice d) (x : DisorderState d) : DisorderState d :=
  (shiftDisorder z x.1, x.2.map (fun σ y => σ (y + z)))

def TorusSubsequenceConverges {d : ℕ} (Ks : ∀ n, Torus d n → ℝ) (t γ : ℝ)
    (j : ℕ → ℕ) (L : JointLaw d) : Prop :=
  StrictMono j ∧ ∀ f : BoundedContinuousFunction (DisorderState d) ℝ,
    Tendsto (fun m => ∫ x, f x ∂torusJointLaw (Ks (j m)) t γ) atTop
      (𝓝 (∫ x, f x ∂(L : Measure (DisorderState d))))

def IsReplicaCylinder {d k : ℕ} (f : (Fin k → Config (Lattice d)) → ℝ) : Prop :=
  ∃ W : Finset (Lattice d), ∀ σ τ, (∀ i x, x ∈ W → σ i x = τ i x) → f σ = f τ

def stateReplicaExpectation {d k : ℕ} (Γ : State (Lattice d))
    (f : (Fin k → Config (Lattice d)) → ℝ) : ℝ :=
  ∫ σ, f σ ∂Measure.pi (fun _ : Fin k => (Γ : Measure (Config (Lattice d))))

def stateEvaluationKernel (α : Type) : Kernel (State α) (Config α) :=
  ⟨ProbabilityMeasure.toMeasure, measurable_subtype_coe⟩

instance stateEvaluationKernel_isMarkov (α : Type) :
    IsMarkovKernel (stateEvaluationKernel α) := by
  constructor
  intro Γ
  change IsProbabilityMeasure (Γ : Measure (Config α))
  infer_instance

theorem magnetization_stronglyMeasurable {α : Type} (x : α) :
    StronglyMeasurable (fun Γ : State α => magnetization Γ x) := by
  have hsign : Measurable (fun b : Bool => if b then (1 : ℝ) else -1) :=
    Measurable.of_discrete
  have h : Measurable (fun σ : Config α => spin σ x) :=
    hsign.comp (measurable_pi_apply x)
  exact h.stronglyMeasurable.integral_kernel (κ := stateEvaluationKernel α)

theorem twoPoint_stronglyMeasurable {α : Type} (x y : α) :
    StronglyMeasurable (fun Γ : State α => twoPoint Γ x y) := by
  have hsign : Measurable (fun b : Bool => if b then (1 : ℝ) else -1) :=
    Measurable.of_discrete
  have h (z : α) : Measurable (fun σ : Config α => spin σ z) :=
    hsign.comp (measurable_pi_apply z)
  exact ((h x).mul (h y)).stronglyMeasurable.integral_kernel (κ := stateEvaluationKernel α)

structure MetastateClaim {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) : Prop where
  tight : ∀ Ks, IsAdmissible K Ks → IsTightMeasureSet (Set.range
    (fun n => torusJointLaw (Ks n) t γ))
  limitExists : ∀ Ks, IsAdmissible K Ks → ∃ j L, TorusSubsequenceConverges Ks t γ j L
  stationary : ∀ L, IsPeriodicLimit K t γ L → ∀ z,
    (L : Measure (DisorderState d)).map (shiftJoint z) = L
  marginal : ∀ L, IsPeriodicLimit K t γ L →
    (L : Measure (DisorderState d)).map Prod.fst = disorderLaw K t γ
  support : ∀ L, IsPeriodicLimit K t γ L →
    ∀ᵐ x ∂(L : Measure (DisorderState d)), IsGibbs x.1 x.2
  disintegration : ∀ L, IsPeriodicLimit K t γ L →
    ∃ κ : Kernel (Disorder (Lattice d)) (State (Lattice d)), ∃ _ : IsMarkovKernel κ,
      (disorderLaw K t γ) ⊗ₘ κ = (L : Measure (DisorderState d)) ∧
      ∀ᵐ ω ∂disorderLaw K t γ, ∀ᵐ Γ ∂κ ω, IsGibbs ω Γ
  replicaConverges : ∀ Ks, IsAdmissible K Ks →
    ∀ j L, TorusSubsequenceConverges Ks t γ j L →
    ∀ (k : ℕ) (f : (Fin k → Config (Lattice d)) → ℝ), IsReplicaCylinder f →
      Tendsto (fun m => ∫ x, stateReplicaExpectation x.2 f
        ∂torusJointLaw (Ks (j m)) t γ) atTop
        (𝓝 (replicaExpectation L (fun _ => f)))

theorem MetastateClaim.periodicLimit {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    (h : MetastateClaim K t γ) {Ks : ∀ n, Torus d n → ℝ} (hKs : IsAdmissible K Ks) :
    ∃ L, IsPeriodicLimit K t γ L := by
  obtain ⟨j, L, hj, hL⟩ := h.limitExists Ks hKs
  exact ⟨L, Ks, hKs, j, hj, hL⟩

def AdmissibleApproximationClaim {d : ℕ} (K : Lattice d → ℝ) : Prop :=
  ∃ Ks, IsAdmissible K Ks

theorem MetastateClaim.nonempty {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    (h : MetastateClaim K t γ) (hApprox : AdmissibleApproximationClaim K) :
    ∃ L, IsPeriodicLimit K t γ L := by
  obtain ⟨_, hKs⟩ := hApprox
  exact h.periodicLimit hKs

def freeExponent {d : ℕ} (W : Finset (Lattice d))
    (ω : Disorder (Lattice d)) (σ : Config W) : ℝ :=
  (∑ e : Bond W, bondValue ω (Sym2.map Subtype.val e.val) *
    spin σ e.val.out.1 * spin σ e.val.out.2) +
    ∑ x : W, fieldValue ω x * spin σ x

def freePartition {d : ℕ} (W : Finset (Lattice d)) (ω : Disorder (Lattice d)) : ℝ :=
  ∑ σ : Config W, Real.exp (freeExponent W ω σ)

def freePairPartition {d : ℕ} (W : Finset (Lattice d)) (ω : Disorder (Lattice d))
    (coupling : ℝ) : ℝ :=
  ∑ σ : Config W × Config W, Real.exp
    (freeExponent W ω σ.1 + freeExponent W ω σ.2 +
      coupling * ∑ x : W, spin σ.1 x * spin σ.2 x)

def conditionalPartition {d : ℕ} (W : Finset (Lattice d)) (ω : Disorder (Lattice d))
    (ζ : Config (Lattice d)) : ℝ :=
  ∑ σ : Config W, Real.exp (localExponent W ω (resample W σ ζ))

def conditionalPairPartition {d : ℕ} (W : Finset (Lattice d)) (ω : Disorder (Lattice d))
    (coupling : ℝ) (ζ : Config (Lattice d) × Config (Lattice d)) : ℝ :=
  ∑ σ : Config W × Config W, Real.exp
    (localExponent W ω (resample W σ.1 ζ.1) +
      localExponent W ω (resample W σ.2 ζ.2) + coupling * ∑ x : W, spin σ.1 x * spin σ.2 x)

def singlePartition {d n : ℕ} (ω : Disorder (Torus d n)) : ℝ :=
  ∑ σ : Config (Torus d n), Real.exp (torusExponent ω σ)

private theorem finiteExpSum_pos {S : Type} [Fintype S] [Nonempty S] (H : S → ℝ) :
    0 < ∑ s, Real.exp (H s) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem freePartition_pos {d : ℕ} (W : Finset (Lattice d)) (ω : Disorder (Lattice d)) :
    0 < freePartition W ω :=
  finiteExpSum_pos _

theorem freePairPartition_pos {d : ℕ} (W : Finset (Lattice d)) (ω : Disorder (Lattice d))
    (coupling : ℝ) : 0 < freePairPartition W ω coupling :=
  finiteExpSum_pos _

theorem conditionalPartition_pos {d : ℕ} (W : Finset (Lattice d))
    (ω : Disorder (Lattice d)) (ζ : Config (Lattice d)) :
    0 < conditionalPartition W ω ζ :=
  finiteExpSum_pos _

theorem conditionalPairPartition_pos {d : ℕ} (W : Finset (Lattice d))
    (ω : Disorder (Lattice d)) (coupling : ℝ) (ζ : Config (Lattice d) × Config (Lattice d)) :
    0 < conditionalPairPartition W ω coupling ζ :=
  finiteExpSum_pos _

theorem singlePartition_pos {d n : ℕ} (ω : Disorder (Torus d n)) :
    0 < singlePartition ω :=
  finiteExpSum_pos _

theorem pairPartition_zero {d n : ℕ} (ω : Disorder (Torus d n)) :
    pairPartition ω 0 = singlePartition ω ^ 2 := by
  simp only [pairPartition, singlePartition, zero_mul, add_zero, Real.exp_add, pow_two]
  rw [Fintype.sum_prod_type]
  exact (Fintype.sum_mul_sum (fun σ : Config (Torus d n) => Real.exp (torusExponent ω σ))
    (fun σ : Config (Torus d n) => Real.exp (torusExponent ω σ))).symm

theorem logPartition_perturbation {S : Type} [Fintype S] [Nonempty S]
    (H H' : S → ℝ) {b : ℝ} (hb : ∀ s, |H s - H' s| ≤ b) :
    |Real.log (∑ s, Real.exp (H s)) - Real.log (∑ s, Real.exp (H' s))| ≤ b := by
  have upper (A B : S → ℝ) (h : ∀ s, A s ≤ B s + b) :
      Real.log (∑ s, Real.exp (A s)) ≤ Real.log (∑ s, Real.exp (B s)) + b := by
    have hz : (∑ s, Real.exp (A s)) ≤ (∑ s, Real.exp (B s)) * Real.exp b := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => by simpa only [Real.exp_add] using Real.exp_le_exp.mpr (h s)
    have hlog := Real.log_le_log (finiteExpSum_pos A) hz
    rwa [Real.log_mul (finiteExpSum_pos B).ne' (Real.exp_pos b).ne', Real.log_exp] at hlog
  apply abs_le.mpr
  constructor
  · have h := upper H' H (fun s => by linarith [(abs_le.mp (hb s)).1])
    linarith
  · have h := upper H H' (fun s => by linarith [(abs_le.mp (hb s)).2])
    linarith

def normalizedLog (cardinality : ℕ) (Z : ℝ) : ℝ := Real.log Z / cardinality

def IsFolner {d : ℕ} (W : ℕ → Finset (Lattice d)) : Prop :=
  (∀ j, (W j).Nonempty) ∧ ∀ z : Lattice d,
    Tendsto (fun j => (((W j).filter (fun x => x + z ∉ W j)).card : ℝ) /
      ((W j).card : ℝ)) atTop (𝓝 0)

def MeanAbsConverges {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (measures : ∀ n, Measure (Ω n)) (f : ∀ n, Ω n → ℝ) (c : ℝ) : Prop :=
  (∀ n, Integrable (f n) (measures n)) ∧
    Tendsto (fun n => ∫ x, |f n x - c| ∂measures n) atTop (𝓝 0)

def conditionalSingleError {d : ℕ} (W : Finset (Lattice d)) (c : ℝ)
    (ω : Disorder (Lattice d)) : ℝ :=
  sSup (Set.range (fun ζ => |normalizedLog W.card (conditionalPartition W ω ζ) - c|))

def conditionalPairError {d : ℕ} (W : Finset (Lattice d)) (coupling c : ℝ)
    (ω : Disorder (Lattice d)) : ℝ :=
  sSup (Set.range (fun ζ => |normalizedLog W.card (conditionalPairPartition W ω coupling ζ) - c|))

structure HasThermodynamicPressures {d : ℕ} (K : Lattice d → ℝ) (t γ one : ℝ)
    (two : ℝ → ℝ) : Prop where
  periodicSingle : ∀ Ks, IsAdmissible K Ks →
    MeanAbsConverges (fun n => disorderLaw (Ks n) t γ)
      (fun n ω => normalizedLog (Fintype.card (Torus d n)) (singlePartition ω)) one
  periodicPair : ∀ Ks, IsAdmissible K Ks → ∀ coupling,
    MeanAbsConverges (fun n => disorderLaw (Ks n) t γ)
      (fun n ω => normalizedLog (Fintype.card (Torus d n)) (pairPartition ω coupling)) (two coupling)
  freeSingle : ∀ W, IsFolner W →
    MeanAbsConverges (fun _ => disorderLaw K t γ)
      (fun j ω => normalizedLog (W j).card (freePartition (W j) ω)) one
  freePair : ∀ W, IsFolner W → ∀ coupling,
    MeanAbsConverges (fun _ => disorderLaw K t γ)
      (fun j ω => normalizedLog (W j).card (freePairPartition (W j) ω coupling)) (two coupling)
  conditionalSingle : ∀ W, IsFolner W →
    MeanAbsConverges (fun _ => disorderLaw K t γ) (fun j => conditionalSingleError (W j) one) 0
  conditionalPair : ∀ W, IsFolner W → ∀ coupling,
    MeanAbsConverges (fun _ => disorderLaw K t γ) (fun j => conditionalPairError (W j) coupling (two coupling)) 0
  factorizesAtZero : two 0 = 2 * one
  incrementConvex : ConvexOn ℝ Set.univ (fun coupling => two coupling - two 0)
  incrementLipschitz : LipschitzWith 1 (fun coupling => two coupling - two 0)

def PressureClaim {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) : Prop :=
  ∃ (one : ℝ) (two : ℝ → ℝ), HasThermodynamicPressures K t γ one two

def WindowCuspClaim {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) : Prop :=
  ∀ L, IsPeriodicLimit K t γ L → ∀ F right left, IsPressure K t γ F →
    HasDerivWithinAt F right (Ioi 0) 0 → HasDerivWithinAt F left (Iio 0) 0 →
    2 * Real.sqrt (Filter.limsup (fun m => windowOverlapVariance L (windowCube d m)) atTop) ≤
      right - left

def magnetizationRange {d : ℕ} (ω : Disorder (Lattice d)) (x : Lattice d) : ℝ :=
  if HasSummableRows ω then
    let values := {m | ∃ Γ : State (Lattice d), IsGibbs ω Γ ∧ magnetization Γ x = m}
    sSup values - sInf values
  else 0

structure NonuniquenessClaim {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) : Prop where
  measurableRange : ∀ x, Measurable (fun ω : Disorder (Lattice d) => magnetizationRange ω x)
  rangeBound : ∀ L, IsPeriodicLimit K t γ L →
    Filter.limsup (fun m => connectedWindowAverage L (windowCube d m)) atTop ≤
      (∫ ω, (magnetizationRange ω 0) ^ 2 ∂disorderLaw K t γ) / 4 ∧
    (∫ ω, (magnetizationRange ω 0) ^ 2 ∂disorderLaw K t γ) / 4 ≤
      ((disorderLaw K t γ) {ω | 0 < magnetizationRange ω 0}).toReal
  distinctMagnetizations : ∀ L, IsPeriodicLimit K t γ L →
    0 < Filter.limsup (fun m => connectedWindowAverage L (windowCube d m)) atTop →
    ∀ᵐ ω ∂disorderLaw K t γ, ∃ (x : Lattice d) (Γ Γ' : State (Lattice d)),
      IsGibbs ω Γ ∧ IsGibbs ω Γ' ∧ magnetization Γ x ≠ magnetization Γ' x

theorem NonuniquenessClaim.distinct_of_positive {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    (h : NonuniquenessClaim K t γ) {L : JointLaw d} (hL : IsPeriodicLimit K t γ L)
    (hpos : 0 < Filter.limsup (fun m => connectedWindowAverage L (windowCube d m)) atTop) :
    ∀ᵐ ω ∂disorderLaw K t γ, ∃ Γ Γ' : State (Lattice d),
      Γ ≠ Γ' ∧ IsGibbs ω Γ ∧ IsGibbs ω Γ' :=
  (h.distinctMagnetizations L hL hpos).mono fun _ ⟨_, Γ, Γ', hΓ, hΓ', hmag⟩ =>
    ⟨Γ, Γ', fun heq => hmag (heq ▸ rfl), hΓ, hΓ'⟩

theorem MeanAbsConverges.tendstoIntegral {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {measures : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (measures n)]
    {f : ∀ n, Ω n → ℝ} {c : ℝ} (h : MeanAbsConverges measures f c) :
    Tendsto (fun n => ∫ x, f n x ∂measures n) atTop (𝓝 c) := by
  obtain ⟨hf, hmean⟩ := h
  rw [Metric.tendsto_atTop] at hmean ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hmean ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hdiff : (∫ x, f n x ∂measures n) - c = ∫ x, (f n x - c) ∂measures n := by
    rw [integral_sub (hf n) (integrable_const c)]
    simp
  rw [Real.dist_eq, hdiff]
  exact lt_of_le_of_lt abs_integral_le_integral_abs
    ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn))

@[simp] theorem card_torus (d n : ℕ) : Fintype.card (Torus d n) = (n + 2) ^ d := by
  simp [Torus]

theorem PressureClaim.increment {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    (h : PressureClaim K t γ) :
    ∃ (F : ℝ → ℝ) (right left : ℝ), IsPressure K t γ F ∧
      HasDerivWithinAt F right (Set.Ioi 0) 0 ∧ HasDerivWithinAt F left (Set.Iio 0) 0 := by
  obtain ⟨_, two, h⟩ := h
  let F : ℝ → ℝ := fun s => two s - two 0
  refine ⟨F, _, _ , ?_, h.incrementConvex.hasDerivWithinAt_rightDeriv_of_mem_interior
    (by simp), h.incrementConvex.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)⟩
  intro Ks hKs coupling
  have hCoupling := h.periodicPair Ks hKs coupling
  have hZero := h.periodicPair Ks hKs 0
  have hDiff := hCoupling.tendstoIntegral.sub hZero.tendstoIntegral
  change Tendsto _ atTop (𝓝 (two coupling - two 0))
  convert hDiff using 1
  funext n
  rw [← integral_sub (hCoupling.1 n) (hZero.1 n), ← integral_div]
  congr with ω
  rw [Real.log_div (pairPartition_pos ω coupling).ne' (pairPartition_pos ω 0).ne']
  simp [normalizedLog, sub_div]

end

end SpinGlass
