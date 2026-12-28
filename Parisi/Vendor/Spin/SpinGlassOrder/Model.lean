-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal Topology

noncomputable section

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Torus (d n : ℕ) := Fin d → ZMod (n + 2)

abbrev Config (α : Type) := α → Bool

abbrev Bond (α : Type) := {e : Sym2 α // ¬e.IsDiag}
abbrev Disorder (α : Type) := Bond α ⊕ α → ℝ
abbrev State (α : Type) := ProbabilityMeasure (Config α)
abbrev DisorderState (d : ℕ) := Disorder (Lattice d) × State (Lattice d)
abbrev JointLaw (d : ℕ) := ProbabilityMeasure (DisorderState d)

def spin {α : Type} (σ : Config α) (x : α) : ℝ := if σ x then 1 else -1

def IsKernel {α : Type} [AddGroup α] (K : α → ℝ) : Prop :=
  (∀ z, 0 ≤ K z) ∧ K 0 = 0 ∧ (∀ z, K (-z) = K z) ∧
    Summable K ∧ (∑' z, K z) = 1

def lacunaryStepRadius (b n : ℕ) : ℕ := 2 ^ (b * (n + 1))

def stepRadius (ell n : ℕ) : ℕ := 2 ^ ((40 * ell + 40) * (n + 1))
def stepError (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (n + 1)
def stepWeight (n : ℕ) : ℝ := 15 / (2 : ℝ) ^ (4 * (n + 1))

def stepFourierOn (R : ℕ) (p : ℤ → ℝ) (θ : ℝ) : ℂ :=
  ∑ z ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
    (p z : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (θ : ℂ))

def stepFourier (ell n : ℕ) (p : ℤ → ℝ) (θ : ℝ) : ℂ :=
  ∑ z ∈ Finset.Icc (-(stepRadius ell n : ℤ)) (stepRadius ell n : ℤ),
    (p z : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (θ : ℂ))

def LacunaryStepBounds (b : ℕ) (C₀ Csize : ℝ) (p : ℕ → ℤ → ℝ) : Prop :=
  ∀ n, IsKernel (p n) ∧
    (∀ z, p n z ≠ 0 → lacunaryStepRadius b n ≤ 2 * z.natAbs ∧ z.natAbs ≤ lacunaryStepRadius b n) ∧
    (((Finset.Icc (-(lacunaryStepRadius b n : ℤ)) (lacunaryStepRadius b n : ℤ)).filter
      (fun z => p n z ≠ 0)).card : ℝ) ≤ Csize * (n + 2 : ℝ) * 4 ^ (n + 1) ∧
    ∀ θ : ℝ, C₀ / ((lacunaryStepRadius b n : ℝ) * stepError n) ≤ |θ| →
      |θ| ≤ Real.pi → ‖stepFourierOn (lacunaryStepRadius b n) (p n) θ‖ ≤ 2 * stepError n

def IsLacunaryStepFamily (b : ℕ) (p : ℕ → ℤ → ℝ) : Prop :=
  ∃ C₀ Csize : ℝ, 0 < C₀ ∧ LacunaryStepBounds b C₀ Csize p

def IsStepFamily (ell : ℕ) (p : ℕ → ℤ → ℝ) : Prop :=
  ∃ C₀ C_ell : ℝ, 0 < C₀ ∧ ∀ n,
    IsKernel (p n) ∧
    (∀ z, p n z ≠ 0 → stepRadius ell n ≤ 2 * z.natAbs ∧ z.natAbs ≤ stepRadius ell n) ∧
    (((Finset.Icc (-(stepRadius ell n : ℤ)) (stepRadius ell n : ℤ)).filter
      (fun z => p n z ≠ 0)).card : ℝ) ≤ C_ell * (n + 2 : ℝ) * 4 ^ (n + 1) ∧
    ∀ θ : ℝ, C₀ / ((stepRadius ell n : ℝ) * stepError n) ≤ |θ| →
      |θ| ≤ Real.pi → ‖stepFourier ell n (p n) θ‖ ≤ 2 * stepError n

def stepMixture (p : ℕ → ℤ → ℝ) (z : ℤ) : ℝ := ∑' n, stepWeight n * p n z
def activeAxes {d : ℕ} (z : Lattice d) : Finset (Fin d) := Finset.univ.filter (fun i => z i ≠ 0)

def nearestNeighbor {d : ℕ} (z : Lattice d) : ℝ :=
  if (activeAxes z).card = 1 ∧ (∀ i, (z i).natAbs ≤ 1) then 1 / (2 * (d : ℝ)) else 0

def coordinateKernel {d : ℕ} (ell : ℕ) (p : ℤ → ℝ) (z : Lattice d) : ℝ :=
  if (activeAxes z).card = ell then (∏ i ∈ activeAxes z, p (z i)) / (d.choose ell : ℝ)
  else 0

def dimensionKernel (d ell : ℕ) (w : ℝ) (p : ℕ → ℤ → ℝ) : Lattice d → ℝ :=
  fun z => (1 - w) * nearestNeighbor z + w * coordinateKernel ell (stepMixture p) z

def retainedMixture (m : ℕ) (p : ℕ → ℤ → ℝ) (z : ℤ) : ℝ :=
  (16 : ℝ) ^ (m - 1) * ∑' n, if m ≤ n + 1 then stepWeight n * p n z else 0

def rangeKernel (d m : ℕ) (p : ℕ → ℤ → ℝ) : Lattice d → ℝ :=
  coordinateKernel d (retainedMixture m p)

def bondValue {α : Type} (ω : Disorder α) (e : Sym2 α) : ℝ :=
  if h : ¬e.IsDiag then ω (Sum.inl ⟨e, h⟩) else 0
def fieldValue {α : Type} (ω : Disorder α) (x : α) : ℝ := ω (Sum.inr x)

def disorderLaw {α : Type} [AddGroup α] (K : α → ℝ) (t γ : ℝ) :
    Measure (Disorder α) :=
  Measure.infinitePi fun e => gaussianReal 0 <| Real.toNNReal <| match e with
    | Sum.inl bond => t * K (bond.val.out.2 - bond.val.out.1)
    | Sum.inr _ => γ

def HasSummableRows {α : Type} (ω : Disorder α) : Prop :=
  ∀ x, Summable (fun y => |bondValue ω (Sym2.mk x y)|)

def localExponent {α : Type} (Λ : Finset α) (ω : Disorder α) (σ : Config α) : ℝ :=
  (∑' e : Bond α, if ∃ x ∈ Λ, x ∈ e.val then
    ω (Sum.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2 else 0) +
    ∑ x ∈ Λ, fieldValue ω x * spin σ x

def resample {α : Type} (Λ : Finset α) (s : Config Λ) (ζ : Config α) : Config α :=
  fun x => if hx : x ∈ Λ then s ⟨x, hx⟩ else ζ x

def IsGibbs {α : Type} (ω : Disorder α) (Γ : State α) : Prop :=
  HasSummableRows ω ∧ ∀ (Λ : Finset α) (A : Set (Config α)), MeasurableSet A →
    ((Γ : Measure (Config α)) A).toReal =
    ∫ ζ, (∑ s : Config Λ, A.indicator (fun _ => (1 : ℝ)) (resample Λ s ζ) *
      Real.exp (localExponent Λ ω (resample Λ s ζ))) /
      (∑ s : Config Λ, Real.exp (localExponent Λ ω (resample Λ s ζ)))
      ∂(Γ : Measure (Config α))

def torusExponent {d n : ℕ} (ω : Disorder (Torus d n)) (σ : Config (Torus d n)) : ℝ :=
  (∑ e : Bond (Torus d n), ω (Sum.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2) +
    ∑ x : Torus d n, fieldValue ω x * spin σ x

def residue {d : ℕ} (n : ℕ) (x : Lattice d) : Torus d n := fun i => (x i : ZMod (n + 2))

def residueSize {d n : ℕ} (z : Torus d n) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (z i).valMinAbs.natAbs)

def torusSqrtTail {d n : ℕ} (K : Torus d n → ℝ) (R : ℕ) : ℝ≥0∞ :=
  ∑ z : Torus d n, if R < residueSize z then ENNReal.ofReal (Real.sqrt (K z)) else 0

def IsAdmissible {d : ℕ} (K : Lattice d → ℝ) (Ks : ∀ n, Torus d n → ℝ) : Prop :=
  (∀ᶠ n in atTop, IsKernel (Ks n)) ∧
    (∀ z, Tendsto (fun n => Ks n (residue n z)) atTop (𝓝 (K z))) ∧
    Tendsto (fun R => Filter.limsup (fun n => torusSqrtTail (Ks n) R) atTop) atTop (𝓝 0)

def repeatDisorder {d n : ℕ} (ω : Disorder (Torus d n)) : Disorder (Lattice d) :=
  fun
    | Sum.inl e => bondValue ω (Sym2.map (residue n) e.val)
    | Sum.inr x => fieldValue ω (residue n x)

def repeatedGibbs {d n : ℕ} (ω : Disorder (Torus d n)) : State (Lattice d) :=
  let weight (σ : Config (Torus d n)) : FiniteMeasure (Config (Lattice d)) :=
    let point : FiniteMeasure (Config (Lattice d)) :=
      ⟨Measure.dirac (fun x => σ (residue n x)), inferInstance⟩
    Real.toNNReal (Real.exp (torusExponent ω σ)) • point
  (∑ σ, weight σ).normalize

def torusJointLaw {d n : ℕ} (K : Torus d n → ℝ) (t γ : ℝ) :
    Measure (DisorderState d) :=
  (disorderLaw K t γ).map fun ω => (repeatDisorder ω, repeatedGibbs ω)

def IsPeriodicLimit {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) (L : JointLaw d) : Prop :=
  ∃ (Ks : ∀ n, Torus d n → ℝ), IsAdmissible K Ks ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ f : BoundedContinuousFunction (DisorderState d) ℝ,
      Tendsto (fun m => ∫ x, f x ∂torusJointLaw (Ks (j m)) t γ) atTop
        (𝓝 (∫ x, f x ∂(L : Measure (DisorderState d))))

def replicaExpectation {d k : ℕ} (L : JointLaw d)
    (f : Disorder (Lattice d) → (Fin k → Config (Lattice d)) → ℝ) : ℝ :=
  ∫ x, (∫ σ, f x.1 σ ∂Measure.pi (fun _ : Fin k => (x.2 : Measure (Config (Lattice d))))) ∂(L : Measure (DisorderState d))

def windowOverlap {α : Type} (W : Finset α) (σ τ : Config α) : ℝ :=
  (∑ x ∈ W, spin σ x * spin τ x) / (W.card : ℝ)

def magnetization {α : Type} (Γ : State α) (x : α) : ℝ :=
  ∫ σ, spin σ x ∂(Γ : Measure _)

def twoPoint {α : Type} (Γ : State α) (x y : α) : ℝ :=
  ∫ σ, spin σ x * spin σ y ∂(Γ : Measure _)

def fullCorrelation {d : ℕ} (L : JointLaw d) (z : Lattice d) : ℝ :=
  ∫ x, (twoPoint x.2 0 z) ^ 2 ∂(L : Measure (DisorderState d))

def connectedCorrelation {d : ℕ} (L : JointLaw d) (z : Lattice d) : ℝ :=
  ∫ x, (twoPoint x.2 0 z - magnetization x.2 0 * magnetization x.2 z) ^ 2 ∂(L : Measure (DisorderState d))

def meanOverlap {d : ℕ} (L : JointLaw d) : ℝ :=
  ∫ x, (magnetization x.2 0) ^ 2 ∂(L : Measure (DisorderState d))

def susceptibility {d : ℕ} (L : JointLaw d) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (connectedCorrelation L z)

abbrev Frequency (d : ℕ) := Fin d → AddCircle (2 * Real.pi)

def IsSpectrum {d : ℕ} (g : Lattice d → ℝ) (ρ : FiniteMeasure (Frequency d)) : Prop :=
  ∀ z, ∫ θ, (∏ i, fourier (z i) (θ i)) ∂(ρ : Measure (Frequency d)) = (g z : ℂ)

def zeroAtom {d : ℕ} (ρ : FiniteMeasure (Frequency d)) : ℝ :=
  ((ρ : Measure (Frequency d)) {0}).toReal

def pairPartition {d n : ℕ} (ω : Disorder (Torus d n)) (coupling : ℝ) : ℝ :=
  ∑ σ : Config (Torus d n) × Config (Torus d n),
    Real.exp (torusExponent ω σ.1 + torusExponent ω σ.2 +
      coupling * ∑ x : Torus d n, spin σ.1 x * spin σ.2 x)

theorem pairPartition_pos {d n : ℕ} (ω : Disorder (Torus d n)) (coupling : ℝ) :
    0 < pairPartition ω coupling := by
  unfold pairPartition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

def IsPressure {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ (Ks : ∀ n, Torus d n → ℝ), IsAdmissible K Ks → ∀ coupling,
    Tendsto (fun n => (∫ ω, Real.log (pairPartition ω coupling / pairPartition ω 0)
      ∂disorderLaw (Ks n) t γ) / ((n + 2 : ℝ) ^ d)) atTop (𝓝 (F coupling))

abbrev OrderParameter := ProbabilityMeasure (Set.Icc (0 : ℝ) 1)

def cumulative (η : OrderParameter) (q : ℝ) : ℝ :=
  ((η : Measure (Set.Icc (0 : ℝ) 1)) {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q}).toReal

def standardNormal : Measure ℝ := gaussianReal 0 1

def gridValue (t : ℝ) (η : OrderParameter) : List ℝ → ℝ → ℝ
  | q :: r :: qs, x =>
    let a := cumulative η q
    let s := Real.sqrt (t * (r - q))
    if 0 < a then
      a⁻¹ * Real.log (∫ z, Real.exp (a * gridValue t η (r :: qs) (x + s * z))
        ∂standardNormal)
    else ∫ z, gridValue t η (r :: qs) (x + s * z) ∂standardNormal
  | _, x => Real.log (2 * Real.cosh x)

def IsTrialGrid (η : OrderParameter) (q : List ℝ) : Prop :=
  q.head? = some 0 ∧ q.getLast? = some 1 ∧ q.Pairwise (· < ·) ∧
    ∀ᵐ x ∂(η : Measure (Set.Icc (0 : ℝ) 1)),
      ((x : Set.Icc (0 : ℝ) 1) : ℝ) ∈ q

def gridFunctional (t γ : ℝ) (η : OrderParameter) (q : List ℝ) : ℝ :=
  (∫ z, gridValue t η q (Real.sqrt γ * z) ∂standardNormal) -
    (t / 2) * (∫ x in (0 : ℝ)..1, x * cumulative η x)

def IsParisiFunctional (t γ : ℝ) (P : OrderParameter → ℝ) : Prop :=
  Continuous P ∧ ∀ η q, IsTrialGrid η q → P η = gridFunctional t γ η q

def IsParisiMinimizer (P : OrderParameter → ℝ) (μ : OrderParameter) : Prop :=
  ∀ η, P μ ≤ P η

def overlapMoment (μ : OrderParameter) (k : ℕ) : ℝ :=
  ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ k ∂(μ : Measure _)

def overlapVariance (μ : OrderParameter) : ℝ := overlapMoment μ 2 - (overlapMoment μ 1) ^ 2

instance disorderLaw_isProbability {α : Type} [AddGroup α] (K : α → ℝ) (t γ : ℝ) :
    IsProbabilityMeasure (disorderLaw K t γ) := by
  unfold disorderLaw
  infer_instance

theorem repeatDisorder_measurable {d n : ℕ} :
    Measurable (repeatDisorder (d := d) (n := n)) := by
  refine measurable_pi_iff.2 fun index => ?_
  cases index with
  | inl e =>
    let x := Sym2.map (residue n) e.val
    change Measurable (fun ω => bondValue ω x)
    by_cases hx : ¬x.IsDiag
    · simpa only [bondValue, dite_eq_left hx] using
        (measurable_pi_apply (X := fun _ : Bond (Torus d n) ⊕ Torus d n => ℝ)
          (Sum.inl ⟨x, hx⟩))
    · simpa only [bondValue, dite_eq_right hx] using
        (measurable_const : Measurable (fun _ : Disorder (Torus d n) => (0 : ℝ)))
  | inr x =>
    exact measurable_pi_apply (Sum.inr (residue n x))

@[fun_prop] theorem torusExponent_measurable {d n : ℕ} (σ : Config (Torus d n)) :
    Measurable (fun ω => torusExponent ω σ) := by
  simp only [torusExponent, fieldValue]
  fun_prop

theorem repeatedGibbs_apply {d n : ℕ} (ω : Disorder (Torus d n))
    (A : Set (Config (Lattice d))) (hA : MeasurableSet A) :
    ((repeatedGibbs ω : State (Lattice d)) : Measure (Config (Lattice d))) A =
      (∑ σ : Config (Torus d n), ENNReal.ofReal (Real.exp (torusExponent ω σ)))⁻¹ *
        ∑ σ : Config (Torus d n), ENNReal.ofReal (Real.exp (torusExponent ω σ)) *
          A.indicator (fun _ => (1 : ℝ≥0∞)) (fun x => σ (residue n x)) := by
  let point (σ : Config (Torus d n)) : FiniteMeasure (Config (Lattice d)) :=
    ⟨Measure.dirac (fun x => σ (residue n x)), inferInstance⟩
  let μ : FiniteMeasure (Config (Lattice d)) :=
    ∑ σ : Config (Torus d n), Real.toNNReal (Real.exp (torusExponent ω σ)) • point σ
  change (μ.normalize : Measure (Config (Lattice d))) A = _
  have heval (s : Set (Config (Lattice d))) (hs : MeasurableSet s) :
      (μ : Measure (Config (Lattice d))) s =
        ∑ σ : Config (Torus d n), ENNReal.ofReal (Real.exp (torusExponent ω σ)) *
          s.indicator (fun _ => (1 : ℝ≥0∞)) (fun x => σ (residue n x)) := by
    simp only [μ, FiniteMeasure.toMeasure_sum, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
    rw [show ((point σ : FiniteMeasure _) : Measure _) =
      Measure.dirac (fun x => σ (residue n x)) from rfl, Measure.dirac_apply' _ hs]
    rfl
  have hmass : ((μ.mass : ℝ≥0) : ℝ≥0∞) =
      ∑ σ : Config (Torus d n), ENNReal.ofReal (Real.exp (torusExponent ω σ)) := by
    rw [FiniteMeasure.ennreal_mass, heval _ MeasurableSet.univ]
    simp
  have hnonzero : μ ≠ 0 := by
    intro h
    let σ : Config (Torus d n) := fun _ => false
    have hle : ENNReal.ofReal (Real.exp (torusExponent ω σ)) ≤
        ∑ u : Config (Torus d n), ENNReal.ofReal (Real.exp (torusExponent ω u)) :=
      Finset.single_le_sum (f := fun u => ENNReal.ofReal (Real.exp (torusExponent ω u)))
        (fun _ _ => zero_le) (Finset.mem_univ σ)
    have hpos := (ENNReal.ofReal_pos.mpr (Real.exp_pos (torusExponent ω σ))).trans_le hle
    simp [h] at hmass
    exact hpos.ne hmass
  rw [μ.toMeasure_normalize_eq_of_nonzero hnonzero,
    Measure.smul_apply, Measure.nnreal_smul_coe_apply,
    ENNReal.coe_inv (μ.mass_nonzero_iff.mpr hnonzero),
    hmass, heval _ hA]

theorem repeatedGibbs_measurable {d n : ℕ} :
    Measurable (repeatedGibbs (d := d) (n := n)) := by
  have h : Measurable (fun ω : Disorder (Torus d n) => (repeatedGibbs ω).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [repeatedGibbs_apply _ A hA]
    fun_prop (disch := exact torusExponent_measurable _)
  exact h.subtype_mk

theorem torusJointLaw_map_measurable {d n : ℕ} :
    Measurable (fun ω : Disorder (Torus d n) => (repeatDisorder ω, repeatedGibbs ω)) :=
  repeatDisorder_measurable.prodMk repeatedGibbs_measurable

instance torusJointLaw_isProbability {d n : ℕ} (K : Torus d n → ℝ) (t γ : ℝ) :
    IsProbabilityMeasure (torusJointLaw K t γ) := by
  unfold torusJointLaw
  infer_instance

end

end SpinGlass
