-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Principal
public import Parisi.Vendor.Spin.SpinGlassOrder.Gibbs
public import Parisi.Vendor.Volume.SpinGlassOrder.CriterionAnalysis
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology

noncomputable section

def angularHaar (d : ℕ) : Measure (Frequency d) :=
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle (T := 2 * Real.pi))

def latticeCharacter {d : ℕ} (z : Lattice d) (θ : Frequency d) : ℂ :=
  ∏ i, fourier (z i) (θ i)

def latticeMultiplier {d : ℕ} (D : Lattice d → ℝ) (θ : Frequency d) : ℝ :=
  ∑' z, D z * (latticeCharacter z θ).re

def latticeKernelMoment {d : ℕ} (L : JointLaw d) (D : Lattice d → ℝ) : ℝ :=
  ∑' z, D z * fullCorrelation L z

structure CriterionData (d : ℕ) where
  first : ℕ
  D : ℕ → Lattice d → ℝ
  S : ℕ → Lattice d → ℝ
  τ : ℕ → ℝ
  e : ℕ → ℝ
  A : ℝ
  B₀ : ℝ
  f : Frequency d → ℝ
  j : Frequency d → ℝ

structure CriterionConditions {d : ℕ} (K : Lattice d → ℝ) (data : CriterionData d) : Prop where
  A_pos : 0 < data.A
  B₀_pos : 0 < data.B₀
  D_kernel : ∀ n ≥ data.first, IsKernel (data.D n)
  S_kernel : ∀ n ≥ data.first, IsKernel (data.S n)
  D_finite : ∀ n ≥ data.first, (Function.support (data.D n)).Finite
  S_finite : ∀ n ≥ data.first, (Function.support (data.S n)).Finite
  τ_pos : ∀ n ≥ data.first, 0 < data.τ n
  τ_le_one : ∀ n ≥ data.first, data.τ n ≤ 1
  e_pos : ∀ n ≥ data.first, 0 < data.e n
  e_le_one : ∀ n ≥ data.first, data.e n ≤ 1
  dominates : ∀ n ≥ data.first, ∀ z, data.τ n * data.D n z ≤ K z
  e_summable : Summable fun n => data.e (n + data.first)
  haar_next : ∀ n ≥ data.first,
    (angularHaar d) {θ | data.A * data.e n <
      |latticeMultiplier (fun z => data.D (n + 1) z - data.D n z) θ|} ≤
      ENNReal.ofReal (data.B₀ * (min (data.τ n) (data.τ (n + 1)) / 2) * data.e n ^ 4)
  haar_aux : ∀ n ≥ data.first,
    (angularHaar d) {θ | data.A * data.e n <
      |latticeMultiplier (fun z => data.S n z - data.D n z) θ|} ≤
      ENNReal.ofReal (data.B₀ * (min (data.τ n) (data.τ (n + 1)) / 2) * data.e n ^ 4)
  D_limit : ∀ θ, Tendsto (fun n => latticeMultiplier (data.D (n + data.first)) θ)
    atTop (𝓝 (data.f θ))
  S_limit : ∀ θ, Tendsto (fun n => latticeMultiplier (data.S (n + data.first)) θ)
    atTop (𝓝 (data.j θ))
  f_le_j : ∀ θ, data.f θ ≤ data.j θ
  eq_indicator : ∀ θ, data.j θ = data.f θ →
    data.f θ = ({0} : Set (Frequency d)).indicator (fun _ => (1 : ℝ)) θ

structure PassedScaleEstimates {d : ℕ} (data : CriterionData d) (L : JointLaw d)
    (Csc : ℝ) : Prop where
  next : ∀ n ≥ data.first,
    |latticeKernelMoment L (data.D (n + 1)) - latticeKernelMoment L (data.D n)| ≤ Csc * data.e n
  aux : ∀ n ≥ data.first,
    latticeKernelMoment L (data.S n) - latticeKernelMoment L (data.D n) ≤ Csc * data.e n

private theorem latticeCharacter_continuous {d : ℕ} (z : Lattice d) :
    Continuous (latticeCharacter z) := by
  unfold latticeCharacter
  exact continuous_finsetProd _ (fun i _ => (fourier (z i)).continuous.comp (continuous_apply i))

private theorem latticeCharacter_norm {d : ℕ} (z : Lattice d) (θ : Frequency d) :
    ‖latticeCharacter z θ‖ = 1 := by
  simp only [latticeCharacter, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private theorem latticeMultiplier_eq_sum {d : ℕ} {D : Lattice d → ℝ}
    (hD : (Function.support D).Finite) (θ : Frequency d) :
    latticeMultiplier D θ = ∑ z ∈ hD.toFinset, D z * (latticeCharacter z θ).re := by
  unfold latticeMultiplier
  apply tsum_eq_sum
  intro z hz
  have hzero : D z = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using hz
  simp [hzero]

theorem latticeMultiplier_continuous {d : ℕ} {D : Lattice d → ℝ}
    (hD : (Function.support D).Finite) : Continuous (latticeMultiplier D) := by
  rw [show latticeMultiplier D = (fun θ => ∑ z ∈ hD.toFinset, D z * (latticeCharacter z θ).re)
    from funext (latticeMultiplier_eq_sum hD)]
  exact continuous_finsetSum _ fun z _ =>
    (Complex.continuous_re.comp (latticeCharacter_continuous z)).const_mul _

theorem latticeMultiplier_abs_le_one {d : ℕ} {D : Lattice d → ℝ}
    (hD : (Function.support D).Finite) (hK : IsKernel D) (θ : Frequency d) :
    |latticeMultiplier D θ| ≤ 1 := by
  rw [latticeMultiplier_eq_sum hD]
  calc
    |∑ z ∈ hD.toFinset, D z * (latticeCharacter z θ).re|
        ≤ ∑ z ∈ hD.toFinset, |D z * (latticeCharacter z θ).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ hD.toFinset, D z := by
      apply Finset.sum_le_sum
      intro z hz
      rw [abs_mul, abs_of_nonneg (hK.1 z)]
      exact mul_le_of_le_one_right (hK.1 z) <|
        (Complex.abs_re_le_norm _).trans_eq (latticeCharacter_norm z θ)
    _ = 1 := by
      have hsum : (∑ z ∈ hD.toFinset, D z) = ∑' z, D z := by
        symm
        apply tsum_eq_sum
        intro z hz
        simpa [Set.Finite.mem_toFinset, Function.mem_support] using hz
      exact hsum.trans hK.2.2.2.2

theorem latticeKernelMoment_eq_integral {d : ℕ} {L : JointLaw d}
    {ρ : FiniteMeasure (Frequency d)} (hρ : IsSpectrum (fullCorrelation L) ρ)
    {D : Lattice d → ℝ} (hD : (Function.support D).Finite) :
    latticeKernelMoment L D = ∫ θ, latticeMultiplier D θ ∂(ρ : Measure (Frequency d)) := by
  have hchar (z : Lattice d) : Integrable (latticeCharacter z) (ρ : Measure (Frequency d)) :=
    (integrable_const (1 : ℝ)).mono' (latticeCharacter_continuous z).aestronglyMeasurable
      (Eventually.of_forall fun θ => (latticeCharacter_norm z θ).le)
  have hre (z : Lattice d) :
      ∫ θ, (latticeCharacter z θ).re ∂(ρ : Measure (Frequency d)) = fullCorrelation L z := by
    have hc : ∫ θ, latticeCharacter z θ ∂(ρ : Measure (Frequency d)) =
        (fullCorrelation L z : ℂ) := hρ z
    change (∫ θ, RCLike.re (latticeCharacter z θ) ∂(ρ : Measure (Frequency d))) = _
    rw [integral_re (hchar z), hc]
    simp
  unfold latticeKernelMoment
  rw [tsum_eq_sum (s := hD.toFinset), show latticeMultiplier D =
      (fun θ => ∑ z ∈ hD.toFinset, D z * (latticeCharacter z θ).re) from
        funext (latticeMultiplier_eq_sum hD)]
  · rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [integral_const_mul, hre]
    · exact fun z _ => ((hchar z).re).const_mul _
  · intro z hz
    have hzero : D z = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using hz
    simp [hzero]

theorem latticeKernelMoment_tendsto_zeroAtom {d : ℕ} {K : Lattice d → ℝ}
    {data : CriterionData d} {L : JointLaw d} {ρ : FiniteMeasure (Frequency d)} {Csc : ℝ}
    (hdata : CriterionConditions K data) (hρ : IsSpectrum (fullCorrelation L) ρ)
    (hScales : PassedScaleEstimates data L Csc) :
    Tendsto (fun n => latticeKernelMoment L (data.D (n + data.first)))
      atTop (𝓝 (zeroAtom ρ)) := by
  have hN (n : ℕ) : data.first ≤ n + data.first := Nat.le_add_left _ _
  have dMeas (n : ℕ) : Measurable (latticeMultiplier (data.D (n + data.first))) :=
    (latticeMultiplier_continuous (hdata.D_finite _ (hN n))).measurable
  have sMeas (n : ℕ) : Measurable (latticeMultiplier (data.S (n + data.first))) :=
    (latticeMultiplier_continuous (hdata.S_finite _ (hN n))).measurable
  have hfMeas := measurable_of_tendsto_metrizable dMeas (tendsto_pi_nhds.mpr hdata.D_limit)
  have hjMeas := measurable_of_tendsto_metrizable sMeas (tendsto_pi_nhds.mpr hdata.S_limit)
  have hErr : Tendsto (fun n => Csc * data.e (n + data.first)) atTop (𝓝 0) := by
    simpa using hdata.e_summable.tendsto_atTop_zero.const_mul Csc
  have hD (n : ℕ) := latticeKernelMoment_eq_integral hρ (hdata.D_finite _ (hN n))
  have hS (n : ℕ) := latticeKernelMoment_eq_integral hρ (hdata.S_finite _ (hN n))
  have hLim := spectral_limit_from_oneSided_comparison
    (ρ := (ρ : Measure (Frequency d))) (measurableSet_singleton 0)
    dMeas sMeas hfMeas hjMeas
    (fun n => latticeMultiplier_abs_le_one (hdata.D_finite _ (hN n)) (hdata.D_kernel _ (hN n)))
    (fun n => latticeMultiplier_abs_le_one (hdata.S_finite _ (hN n)) (hdata.S_kernel _ (hN n)))
    hdata.D_limit hdata.S_limit hdata.f_le_j hdata.eq_indicator hErr
    (fun n => by rw [← hD n, ← hS n]; exact hScales.aux _ (hN n))
  simpa only [← hD, measureReal_def, zeroAtom] using hLim

theorem criterionAtomError {d : ℕ} {K : Lattice d → ℝ} {data : CriterionData d}
    {L : JointLaw d} {ρ : FiniteMeasure (Frequency d)} {Csc m₂ B : ℝ}
    (hdata : CriterionConditions K data) (hρ : IsSpectrum (fullCorrelation L) ρ)
    (hCsc : 0 ≤ Csc) (hScales : PassedScaleEstimates data L Csc)
    (hanchor : |latticeKernelMoment L (data.D data.first) - m₂| ≤ B) :
    |zeroAtom ρ - m₂| ≤ B + Csc * ∑' n, data.e (n + data.first) := by
  rw [← tsum_mul_left]
  apply distance_bound_of_summable_scale_errors
    (latticeKernelMoment_tendsto_zeroAtom hdata hρ hScales) (hdata.e_summable.mul_left Csc)
  · exact fun n => mul_nonneg hCsc (hdata.e_pos _ (Nat.le_add_left _ _)).le
  · intro n
    simpa only [Nat.add_right_comm n 1 data.first] using
      hScales.next (n + data.first) (Nat.le_add_left _ _)
  · simpa only [zero_add] using hanchor

structure CriterionWindow {d : ℕ} (L : JointLaw d) : Prop where
  full : ∃! ρ, IsSpectrum (fullCorrelation L) ρ
  connected : ∃! ν, IsSpectrum (connectedCorrelation L) ν
  variance : ∀ ρ, IsSpectrum (fullCorrelation L) ρ →
    Tendsto (fun m => windowOverlapVariance L (windowCube d m)) atTop
      (𝓝 (zeroAtom ρ - meanOverlap L ^ 2))
  connectedPairs : ∀ ν, IsSpectrum (connectedCorrelation L) ν →
    Tendsto (fun m => connectedWindowAverage L (windowCube d m)) atTop (𝓝 (zeroAtom ν))
  connectedCube : ∀ ν, IsSpectrum (connectedCorrelation L) ν →
    Tendsto (fun m => (∑ z ∈ windowCube d m, connectedCorrelation L z) / (windowCube d m).card)
      atTop (𝓝 (zeroAtom ν))

def FieldWindowIdentity {d : ℕ} (L : JointLaw d) : Prop :=
  ∀ ρ ν, IsSpectrum (fullCorrelation L) ρ → IsSpectrum (connectedCorrelation L) ν →
    3 * zeroAtom ν = zeroAtom ρ - meanOverlap L ^ 2

def ZeroWindowIdentity {d : ℕ} (L : JointLaw d) : Prop :=
  meanOverlap L = 0 ∧ connectedCorrelation L = fullCorrelation L

theorem ZeroWindowIdentity.atom_eq {d : ℕ} {L : JointLaw d} (hZero : ZeroWindowIdentity L)
    (hwindow : CriterionWindow L) {ρ ν : FiniteMeasure (Frequency d)}
    (hρ : IsSpectrum (fullCorrelation L) ρ) (hν : IsSpectrum (connectedCorrelation L) ν) :
    zeroAtom ν = zeroAtom ρ := by
  have hν' : IsSpectrum (fullCorrelation L) ν := hZero.2 ▸ hν
  rw [hwindow.full.unique hν' hρ]

theorem windowCube_card_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun m => ((windowCube d m).card : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ)) _ tendsto_natCast_atTop_atTop
  intro m
  have hcard : (windowCube d m).card = (2 * m + 1) ^ d := by
    rw [windowCube, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  have hm : m ≤ (2 * m + 1) ^ d := by
    calc
      m ≤ 2 * m + 1 := by omega
      _ ≤ (2 * m + 1) ^ d := le_self_pow₀ (by omega) hd.ne'
  exact_mod_cast hcard ▸ hm

theorem CriterionWindow.susceptibility_eq_top {d : ℕ} (hd : 0 < d) {L : JointLaw d}
    (hwindow : CriterionWindow L) {ν : FiniteMeasure (Frequency d)}
    (hν : IsSpectrum (connectedCorrelation L) ν) (ha : 0 < zeroAtom ν) :
    susceptibility L = ∞ :=
  tsum_eq_top_of_positive_window_average
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (windowCube_card_tendsto hd)
    (hwindow.connectedCube ν hν) ha

private theorem integral_unitInterval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ 1 := by
  constructor
  · exact integral_nonneg fun x => (hf x).1
  · have h := integral_mono_of_nonneg (μ := μ) (Eventually.of_forall fun x => (hf x).1)
      (integrable_const (1 : ℝ)) (Eventually.of_forall fun x => (hf x).2)
    simpa using h

theorem meanOverlap_unitInterval {d : ℕ} (L : JointLaw d) :
    0 ≤ meanOverlap L ∧ meanOverlap L ≤ 1 := by
  apply integral_unitInterval
  intro x
  refine ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := (x.2 : Measure (Config (Lattice d))))
    (C := 1) (f := fun σ => spin σ 0) (Eventually.of_forall fun σ : Config (Lattice d) => by
      unfold spin
      split <;> norm_num)
  simpa [magnetization, Real.norm_eq_abs, measureReal_def] using h

theorem overlapMoment_one_unitInterval (μ : OrderParameter) :
    0 ≤ overlapMoment μ 1 ∧ overlapMoment μ 1 ≤ 1 := by
  apply integral_unitInterval
  intro q
  simpa only [pow_one, Set.mem_Icc] using q.property

theorem criterionFieldAtomError {d : ℕ} {L : JointLaw d} {μ : OrderParameter}
    {ρ ν : FiniteMeasure (Frequency d)} {R S : ℝ}
    (hidentity : 3 * zeroAtom ν = zeroAtom ρ - meanOverlap L ^ 2)
    (hR : |zeroAtom ρ - overlapMoment μ 2| ≤ R)
    (hS : |meanOverlap L - overlapMoment μ 1| ≤ S) :
    |3 * zeroAtom ν - overlapVariance μ| ≤ R + 2 * S := by
  obtain ⟨hq₀, hq₁⟩ := meanOverlap_unitInterval L
  obtain ⟨hm₀, hm₁⟩ := overlapMoment_one_unitInterval μ
  have hS₀ : 0 ≤ S := (abs_nonneg _).trans hS
  have hsq : |meanOverlap L ^ 2 - overlapMoment μ 1 ^ 2| ≤ 2 * S := by
    rw [show meanOverlap L ^ 2 - overlapMoment μ 1 ^ 2 =
      (meanOverlap L - overlapMoment μ 1) * (meanOverlap L + overlapMoment μ 1) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hq₀ hm₀), mul_comm 2 S]
    exact mul_le_mul hS (by linarith) (add_nonneg hq₀ hm₀) hS₀
  rw [hidentity, overlapVariance,
    show zeroAtom ρ - meanOverlap L ^ 2 - (overlapMoment μ 2 - overlapMoment μ 1 ^ 2) =
      (zeroAtom ρ - overlapMoment μ 2) - (meanOverlap L ^ 2 - overlapMoment μ 1 ^ 2)
      by ring]
  calc
    |zeroAtom ρ - overlapMoment μ 2 - (meanOverlap L ^ 2 - overlapMoment μ 1 ^ 2)| ≤
        |zeroAtom ρ - overlapMoment μ 2| + |meanOverlap L ^ 2 - overlapMoment μ 1 ^ 2| := by
      simpa [abs_neg] using abs_sub_le (zeroAtom ρ - overlapMoment μ 2) 0
        (meanOverlap L ^ 2 - overlapMoment μ 1 ^ 2)
    _ ≤ R + 2 * S := add_le_add hR hsq

theorem criterionFieldWithin {d : ℕ} {L : JointLaw d} {μ : OrderParameter} {R S ε : ℝ}
    (hField : FieldWindowIdentity L)
    (hR : ∀ ρ, IsSpectrum (fullCorrelation L) ρ → |zeroAtom ρ - overlapMoment μ 2| ≤ R)
    (hS : |meanOverlap L - overlapMoment μ 1| ≤ S)
    (hRε : R < ε) (hSε : S < ε) (hAε : (R + 2 * S) / 3 < ε) :
    FieldWithin μ L ε := by
  intro ρ ν hρ hν
  refine ⟨(hR ρ hρ).trans_lt hRε, hS.trans_lt hSε, ?_⟩
  have hrescaled : R + 2 * S < 3 * ε := by
    simpa [mul_comm] using (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hAε
  have he := (criterionFieldAtomError (hField ρ ν hρ hν) (hR ρ hρ) hS).trans_lt hrescaled
  rw [show 3 * zeroAtom ν - overlapVariance μ =
      3 * (zeroAtom ν - overlapVariance μ / 3) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at he
  linarith

theorem criterionZeroWithin {d : ℕ} {L : JointLaw d} {μ : OrderParameter} {R ε : ℝ}
    (hWindow : CriterionWindow L) (hZero : ZeroWindowIdentity L)
    (hR : ∀ ρ, IsSpectrum (fullCorrelation L) ρ → |zeroAtom ρ - overlapMoment μ 2| ≤ R)
    (hRε : R < ε) :
    ZeroWithin μ L ε := by
  intro ν hν
  obtain ⟨ρ, hρ⟩ := hWindow.full.exists
  rw [hZero.atom_eq hWindow hρ hν]
  exact (hR ρ hρ).trans_lt hRε

private theorem sqrt_two_le_double {v x : ℝ} (h : 2 * v ≤ 4 * x) :
    Real.sqrt (2 * v) ≤ 2 * Real.sqrt x := by
  calc
    Real.sqrt (2 * v) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem criterionFieldOrder {d : ℕ} {K : Lattice d → ℝ} {t γ R S : ℝ} {μ : OrderParameter}
    (hd : 0 < d) (hK : IsKernel K) (hsum : Summable fun z => Real.sqrt (K z))
    (hNonempty : ∃ L, IsPeriodicLimit K t γ L)
    (hPressure : PressureClaim K t γ) (hCusp : WindowCuspClaim K t γ)
    (hNonunique : NonuniquenessClaim K t γ)
    (hWindow : ∀ L, IsPeriodicLimit K t γ L → CriterionWindow L)
    (hField : ∀ L, IsPeriodicLimit K t γ L → FieldWindowIdentity L)
    (hR : ∀ L, IsPeriodicLimit K t γ L → ∀ ρ, IsSpectrum (fullCorrelation L) ρ →
      |zeroAtom ρ - overlapMoment μ 2| ≤ R)
    (hS : ∀ L, IsPeriodicLimit K t γ L → |meanOverlap L - overlapMoment μ 1| ≤ S)
    (hv : 0 < overlapVariance μ) (hSmall : R + 2 * S ≤ overlapVariance μ / 2) :
    FieldOrder K t γ μ := by
  have hAtom (L : JointLaw d) (hL : IsPeriodicLimit K t γ L) (ν : FiniteMeasure (Frequency d))
      (hν : IsSpectrum (connectedCorrelation L) ν) : overlapVariance μ / 6 ≤ zeroAtom ν := by
    obtain ⟨ρ, hρ⟩ := (hWindow L hL).full.exists
    have he := criterionFieldAtomError (hField L hL ρ ν hρ hν) (hR L hL ρ hρ) (hS L hL)
    linarith [(abs_le.mp (he.trans hSmall)).1]
  have hAE : ∀ᵐ ω ∂disorderLaw K t γ, ∃ Γ Γ' : State (Lattice d),
      Γ ≠ Γ' ∧ IsGibbs ω Γ ∧ IsGibbs ω Γ' := by
    obtain ⟨L, hL⟩ := hNonempty
    obtain ⟨ν, hν⟩ := (hWindow L hL).connected.exists
    apply hNonunique.distinct_of_positive hL
    rw [((hWindow L hL).connectedPairs ν hν).limsup_eq]
    linarith [hAtom L hL ν hν]
  obtain ⟨F, right, left, hF, hr, hl⟩ := hPressure.increment
  refine ⟨hK, hsum, hNonempty, hAE, F, right, left, hF, hr, hl, ?_⟩
  intro L hL
  have hW := hWindow L hL
  obtain ⟨ρ, hρ⟩ := hW.full.exists
  obtain ⟨ν, hν⟩ := hW.connected.exists
  refine ⟨hW.full, hW.connected, hW.susceptibility_eq_top hd hν (by linarith [hAtom L hL ν hν]), ?_⟩
  intro ν' hν'
  have ha := hAtom L hL ν' hν'
  have hdelta := hCusp L hL F right left hF hr hl
  rw [(hW.variance ρ hρ).limsup_eq, ← hField L hL ρ ν' hρ hν'] at hdelta
  exact ⟨ha, hdelta, sqrt_two_le_double (by linarith)⟩

theorem criterionZeroOrder {d : ℕ} {K : Lattice d → ℝ} {t R : ℝ} {μ : OrderParameter}
    (hd : 0 < d) (hK : IsKernel K) (hsum : Summable fun z => Real.sqrt (K z))
    (hNonempty : ∃ L, IsPeriodicLimit K t 0 L)
    (hPressure : PressureClaim K t 0) (hCusp : WindowCuspClaim K t 0)
    (hNonunique : NonuniquenessClaim K t 0)
    (hWindow : ∀ L, IsPeriodicLimit K t 0 L → CriterionWindow L)
    (hZero : ∀ L, IsPeriodicLimit K t 0 L → ZeroWindowIdentity L)
    (hR : ∀ L, IsPeriodicLimit K t 0 L → ∀ ρ, IsSpectrum (fullCorrelation L) ρ →
      |zeroAtom ρ - overlapMoment μ 2| ≤ R)
    (hm : 0 < overlapMoment μ 2) (hSmall : R ≤ overlapMoment μ 2 / 2) :
    ZeroOrder K t μ := by
  have hAtom (L : JointLaw d) (hL : IsPeriodicLimit K t 0 L) (ν : FiniteMeasure (Frequency d))
      (hν : IsSpectrum (connectedCorrelation L) ν) : overlapMoment μ 2 / 2 ≤ zeroAtom ν := by
    obtain ⟨ρ, hρ⟩ := (hWindow L hL).full.exists
    rw [(hZero L hL).atom_eq (hWindow L hL) hρ hν]
    linarith [(abs_le.mp ((hR L hL ρ hρ).trans hSmall)).1]
  have hAE : ∀ᵐ ω ∂disorderLaw K t 0, ∃ Γ Γ' : State (Lattice d),
      Γ ≠ Γ' ∧ IsGibbs ω Γ ∧ IsGibbs ω Γ' := by
    obtain ⟨L, hL⟩ := hNonempty
    obtain ⟨ν, hν⟩ := (hWindow L hL).connected.exists
    apply hNonunique.distinct_of_positive hL
    rw [((hWindow L hL).connectedPairs ν hν).limsup_eq]
    linarith [hAtom L hL ν hν]
  obtain ⟨F, right, left, hF, hr, hl⟩ := hPressure.increment
  refine ⟨hK, hsum, hNonempty, hAE, F, right, left, hF, hr, hl, ?_⟩
  intro L hL
  have hW := hWindow L hL
  have hZ := hZero L hL
  obtain ⟨ν, hν⟩ := hW.connected.exists
  refine ⟨hW.full, hW.connected, hZ.1, hZ.2,
    hW.susceptibility_eq_top hd hν (by linarith [hAtom L hL ν hν]), ?_⟩
  intro ρ ν' hρ hν'
  have ha := hAtom L hL ν' hν'
  have heq := hZ.atom_eq hW hρ hν'
  have hdelta := hCusp L hL F right left hF hr hl
  rw [(hW.variance ρ hρ).limsup_eq, hZ.1, zero_pow (by decide), sub_zero, ← heq] at hdelta
  exact ⟨heq, ha, hdelta, sqrt_two_le_double (by linarith)⟩

end

end SpinGlass
