-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Model
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical Topology

noncomputable section

section SpinMonomials

variable {S I : Type} [Fintype S] [Fintype I]

def spinMonomial (sites : I → Finset S) (i : I) (σ : Config S) : ℝ :=
  ∏ x ∈ sites i, spin σ x

def standardGaussianVector (I : Type) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi fun _ : I ↦ standardNormal

theorem standardGaussianScale_preserving (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    MeasurePreserving (fun g i ↦ Real.sqrt (v i) * g i) (standardGaussianVector I)
      (Measure.pi fun i ↦ gaussianReal 0 (Real.toNNReal (v i))) := by
  unfold standardGaussianVector
  apply measurePreserving_pi
  intro i
  refine ⟨by fun_prop, ?_⟩
  rw [standardNormal, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact Subtype.ext (by simp [Real.sq_sqrt (hv i), Real.toNNReal_of_nonneg (hv i)])

def monomialExponent (sites : I → Finset S) (v g : I → ℝ) (σ : Config S) : ℝ :=
  ∑ i, Real.sqrt (v i) * g i * spinMonomial sites i σ

def monomialPartition (sites : I → Finset S) (v g : I → ℝ) : ℝ :=
  ∑ σ : Config S, Real.exp (monomialExponent sites v g σ)

theorem monomialPartition_pos (sites : I → Finset S) (v g : I → ℝ) :
    0 < monomialPartition sites v g := by
  unfold monomialPartition
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

def monomialGibbsWeight (sites : I → Finset S) (v g : I → ℝ) (σ : Config S) : ℝ :=
  Real.exp (monomialExponent sites v g σ) / monomialPartition sites v g

def meanSpinMonomial (sites : I → Finset S) (v g : I → ℝ) (i : I) : ℝ :=
  ∑ σ : Config S, monomialGibbsWeight sites v g σ * spinMonomial sites i σ

def monomialPressure (sites : I → Finset S) (v : I → ℝ) : ℝ :=
  ∫ g, Real.log (monomialPartition sites v g) ∂standardGaussianVector I

def varianceDomain (I : Type) : Set (I → ℝ) := {v | ∀ i, 0 ≤ v i}

def monomialVarianceSlope (sites : I → Finset S) (v : I → ℝ) (i : I) : ℝ :=
  (1 - ∫ g, (meanSpinMonomial sites v g i) ^ 2 ∂standardGaussianVector I) / 2

def affineVariances (v direction : I → ℝ) (s : ℝ) : I → ℝ :=
  fun i ↦ v i + s * direction i

def spinProduct (σ η : Config S) : Config S := fun x ↦ decide (σ x = η x)

def disorderSignChange (sites : I → Finset S) (g : I → ℝ) (σ : Config S) : I → ℝ :=
  fun i ↦ g i * spinMonomial sites i σ

def twoReplicaPosteriorWeight (sites : I → Finset S) (v g : I → ℝ) (η : Config S) : ℝ :=
  monomialGibbsWeight sites v g (fun _ ↦ true) * monomialGibbsWeight sites v g η

def TwoReplicaSignChange : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (sites : I → Finset S) (v : I → ℝ)
    (η : Config S) (f : (I → ℝ) → ℝ), Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    (∫ g, ∑ σ : Config S, monomialGibbsWeight sites v g σ *
      monomialGibbsWeight sites v g (spinProduct σ η) * f (disorderSignChange sites g σ)
      ∂standardGaussianVector I) =
    Fintype.card (Config S) *
      (∫ g, twoReplicaPosteriorWeight sites v g η * f g ∂standardGaussianVector I)

def PhysicalHeat : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (sites : I → Finset S),
    ConcaveOn ℝ (varianceDomain I) (monomialPressure sites) ∧
    (∀ v ∈ varianceDomain I, ∀ i,
      HasDerivWithinAt (fun u ↦ monomialPressure sites (Function.update v i u))
        (monomialVarianceSlope sites v i) (Ici 0) (v i)) ∧
    (∀ (v direction : I → ℝ) (a b : ℝ), a < b →
      (∀ s ∈ Icc a b, affineVariances v direction s ∈ varianceDomain I) →
      ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun u ↦ monomialPressure sites (affineVariances v direction u))
          (∑ i, direction i * monomialVarianceSlope sites (affineVariances v direction s) i)
          (Icc a b) s)

end SpinMonomials

section FiniteVolumes

variable {V : Type} [Fintype V]

def finiteExponent (ω : Disorder V) (σ : Config V) : ℝ :=
  (∑ e : Bond V, ω (.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2) +
    ∑ x : V, fieldValue ω x * spin σ x

def finitePartition (ω : Disorder V) : ℝ :=
  ∑ σ : Config V, Real.exp (finiteExponent ω σ)

theorem finitePartition_pos (ω : Disorder V) : 0 < finitePartition ω := by
  unfold finitePartition
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

def finiteGibbsMean (ω : Disorder V) (f : Config V → ℝ) : ℝ :=
  (∑ σ : Config V, Real.exp (finiteExponent ω σ) * f σ) / finitePartition ω

variable [AddCommGroup V]

def finiteProfilePressure (A : V → ℝ) (γ : ℝ) : ℝ :=
  (∫ ω, Real.log (finitePartition ω) ∂disorderLaw A 1 γ) / Fintype.card V

def finitePressure (B : V → ℝ) (t γ : ℝ) : ℝ :=
  finiteProfilePressure (fun z ↦ t * B z) γ

def finitePairSquare (B : V → ℝ) (t γ : ℝ) (z : V) : ℝ :=
  ∫ ω, (finiteGibbsMean ω (fun σ ↦ spin σ 0 * spin σ z)) ^ 2 ∂disorderLaw B t γ

def finiteKernelMoment (B D : V → ℝ) (t γ : ℝ) : ℝ :=
  ∑ z, D z * finitePairSquare B t γ z

def finiteMeanOverlap (B : V → ℝ) (t γ : ℝ) : ℝ :=
  ∫ ω, (finiteGibbsMean ω (fun σ ↦ spin σ 0)) ^ 2 ∂disorderLaw B t γ

def finiteSquaredMass (B : V → ℝ) : ℝ := ∑ z, (B z) ^ 2

def IsFiniteProbability (B : V → ℝ) : Prop := (∀ z, 0 ≤ B z) ∧ (∑ z, B z) = 1

def finiteMultiplier (T : V → ℝ) (χ : AddChar V ℂ) : ℂ :=
  ∑ z, (T z : ℂ) * χ z

def multiplierFraction (T : V → ℝ) (κ : ℝ) : ℝ :=
  ((Finset.univ.filter fun χ : AddChar V ℂ ↦ κ < ‖finiteMultiplier T χ‖).card : ℝ) /
    Fintype.card V

def finiteMonomialSites : Bond V ⊕ V → Finset V
  | .inl e => {e.val.out.1, e.val.out.2}
  | .inr x => {x}

def finiteMonomialVariances (A : V → ℝ) (γ : ℝ) : Bond V ⊕ V → ℝ
  | .inl e => A (e.val.out.2 - e.val.out.1)
  | .inr _ => γ

theorem finiteExponent_standardGaussian (A : V → ℝ) (γ : ℝ)
    (g : Disorder V) (σ : Config V) :
    finiteExponent (fun i ↦ Real.sqrt (finiteMonomialVariances A γ i) * g i) σ =
      monomialExponent finiteMonomialSites (finiteMonomialVariances A γ) g σ := by
  unfold monomialExponent finiteExponent
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    have hd : e.val.out.1 ≠ e.val.out.2 := by
      intro h
      apply e.property
      rw [← (show Sym2.mk e.val.out.1 e.val.out.2 = e.val from e.val.out_eq), Sym2.mk_isDiag_iff]
      exact h
    unfold spinMonomial finiteMonomialSites
    rw [Finset.prod_insert (by simpa using hd), Finset.prod_singleton]
    ring
  · apply Finset.sum_congr rfl
    intro x _
    simp [fieldValue, spinMonomial, finiteMonomialSites]

omit [AddCommGroup V] in
private theorem measurable_finiteLogPartition : Measurable (fun ω : Disorder V ↦
    Real.log (finitePartition ω)) := by
  unfold finitePartition finiteExponent fieldValue
  fun_prop

theorem finiteProfilePressure_monomial (A : V → ℝ) (γ : ℝ) (hA : ∀ z, 0 ≤ A z) (hγ : 0 ≤ γ) :
    finiteProfilePressure A γ =
      monomialPressure finiteMonomialSites (finiteMonomialVariances A γ) / Fintype.card V := by
  have hvar : ∀ i, 0 ≤ finiteMonomialVariances A γ i := by
    intro i
    cases i with
    | inl e => exact hA _
    | inr x => exact hγ
  have hpres := standardGaussianScale_preserving (finiteMonomialVariances A γ) hvar
  have hmap : (standardGaussianVector (Bond V ⊕ V)).map
      (fun g i ↦ Real.sqrt (finiteMonomialVariances A γ i) * g i) = disorderLaw A 1 γ := by
    rw [hpres.map_eq, disorderLaw, Measure.infinitePi_eq_pi]
    congr 1
    funext i
    cases i <;> simp [finiteMonomialVariances]
  unfold finiteProfilePressure monomialPressure
  rw [← hmap, integral_map hpres.aemeasurable measurable_finiteLogPartition.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards with g
  simp only [finitePartition, monomialPartition, finiteExponent_standardGaussian]

end FiniteVolumes

section Grid

variable {V : Type} [Fintype V]

def gridDisorderLaw (M : Bond V → ℝ) (γ : ℝ) : Measure (Disorder V) :=
  Measure.pi fun i : Bond V ⊕ V ↦
    gaussianReal 0 (Real.toNNReal (i.elim M (fun _ ↦ γ)))

def gridHeat (ρ : ℝ) (f : (V → ℝ) → ℝ) (x : V → ℝ) : ℝ :=
  ∫ z, f (fun i ↦ x i + Real.sqrt ρ * z i) ∂standardGaussianVector V

def finiteGridValue (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) : List ℝ → (V → ℝ) → ℝ
  | q :: r :: levels, x =>
    let a := cumulative ν q
    let next := finiteGridValue bonds c ν (r :: levels)
    if 0 < a then a⁻¹ * Real.log (gridHeat (c * (r - q)) (fun y ↦ Real.exp (a * next y)) x)
    else gridHeat (c * (r - q)) next x
  | _, x => Real.log (finitePartition (Sum.elim bonds x))

def finiteGridTrial (M : Bond V → ℝ) (c γ : ℝ) (ν : OrderParameter) (levels : List ℝ) : ℝ :=
  (∫ ω, finiteGridValue (fun e ↦ ω (.inl e)) c ν levels (fun i ↦ fieldValue ω i)
    ∂gridDisorderLaw M γ) / Fintype.card V -
    (c / 2) * (∫ q in (0 : ℝ)..1, q * cumulative ν q)

def IsFiniteGridMinimizer (M : Bond V → ℝ) (c γ : ℝ) (ν : OrderParameter) (levels : List ℝ) : Prop :=
  IsTrialGrid ν levels ∧ ∀ η, IsTrialGrid η levels →
    finiteGridTrial M c γ ν levels ≤ finiteGridTrial M c γ η levels

def tiltedGridStep (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (q r : ℝ) (tail : List ℝ) (x : V → ℝ) (f : (V → ℝ) → ℝ) : ℝ :=
  let a := cumulative ν q
  let curr := finiteGridValue bonds c ν (q :: r :: tail) x
  let next := finiteGridValue bonds c ν (r :: tail)
  gridHeat (c * (r - q)) (fun y ↦ Real.exp (a * (next y - curr)) * f y) x

def GridStepNormalization : Prop :=
  ∀ (V : Type) [Fintype V], ∀ (bonds : Bond V → ℝ) (c : ℝ), 0 ≤ c →
    ∀ (ν : OrderParameter) (q r : ℝ) (earlier tail : List ℝ),
      IsTrialGrid ν (earlier ++ q :: r :: tail) →
      ∀ x, tiltedGridStep bonds c ν q r tail x (fun _ ↦ 1) = 1

def gridContinuationMean (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (f : Config V → ℝ) : List ℝ → (V → ℝ) → ℝ
  | q :: r :: levels, x => tiltedGridStep bonds c ν q r levels x
    (gridContinuationMean bonds c ν f (r :: levels))
  | _, x => finiteGibbsMean (Sum.elim bonds x) f

def gridHistoryMean (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (tail : List ℝ) (f : (V → ℝ) → ℝ) : List ℝ → (V → ℝ) → ℝ
  | q :: r :: earlier, x => tiltedGridStep bonds c ν q r (earlier ++ tail) x
    (gridHistoryMean bonds c ν tail f (r :: earlier))
  | _, x => f x

def finiteGridReplicaMean (M : Bond V → ℝ) (c γ : ℝ) (ν : OrderParameter)
    (levels : List ℝ) (q : ℝ) (f : Config V → Config V → ℝ) : ℝ :=
  let earlier := levels.filter (fun r ↦ r < q) ++ [q]
  let tail := levels.filter (fun r ↦ q < r)
  ∫ ω, gridHistoryMean (fun e ↦ ω (.inl e)) c ν tail (fun x ↦
    let weight (σ : Config V) := gridContinuationMean (fun e ↦ ω (.inl e)) c ν
      (fun τ ↦ if τ = σ then 1 else 0) (q :: tail) x
    ∑ σ, ∑ τ, weight σ * weight τ * f σ τ) earlier (fun i ↦ fieldValue ω i)
    ∂gridDisorderLaw M γ

def gridSiteOverlap (σ τ : Config V) (i : V) : ℝ := spin σ i * spin τ i

def gridAverage (M : Bond V → ℝ) (c γ : ℝ) (ν : OrderParameter) (levels : List ℝ)
    (f : ℝ → Config V → Config V → ℝ) : ℝ :=
  ∫ q : Set.Icc (0 : ℝ) 1, finiteGridReplicaMean M c γ ν levels q (f q) ∂(ν : Measure _)

def gridOverlapMean (M : Bond V → ℝ) (c γ : ℝ) (ν : OrderParameter) (levels : List ℝ)
    (q : ℝ) : ℝ :=
  finiteGridReplicaMean M c γ ν levels q (fun σ τ ↦
    (∑ i, gridSiteOverlap σ τ i) / Fintype.card V)

def GridSupportBound : Prop :=
  ∀ (V : Type) [Fintype V], 1 ≤ Fintype.card V →
    ∀ (M : Bond V → ℝ) (c γ : ℝ), (∀ e, 0 ≤ M e) → 0 < c → 0 ≤ γ →
    ∀ (ν : OrderParameter) (k : ℕ), 0 < k →
      let levels := (List.range (k + 1)).map (fun j ↦ (j : ℝ) / k)
      IsFiniteGridMinimizer M c γ ν levels →
      ∀ q : Set.Icc (0 : ℝ) 1, 0 < ((ν : Measure _) {q}).toReal →
        |gridOverlapMean M c γ ν levels q - q| ≤ 1 / (2 * (k : ℝ))

variable [AddCommGroup V]

def gridBondProfile (B : V → ℝ) (s : ℝ) (e : Bond V) : ℝ :=
  s * B (e.val.out.2 - e.val.out.1)

def gridShiftedQuadratic (B : V → ℝ) (q : ℝ) (σ τ : Config V) : ℝ :=
  ((∑ i, ∑ j, (gridSiteOverlap σ τ i - q) * B (j - i) * (gridSiteOverlap σ τ j - q)) : ℝ) /
    Fintype.card V

def GridTotalVarianceDerivative : Prop :=
  ∀ (V : Type) [Fintype V] [AddCommGroup V], 2 ≤ Fintype.card V →
    ∀ (B : V → ℝ), IsKernel B → ∀ t γ : ℝ, 0 < t → 0 ≤ γ →
    ∀ (ν : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels →
      let F (s : ℝ) := finiteGridTrial (gridBondProfile B s) (t - s) γ ν levels
      F t = finitePressure B t γ ∧ F 0 = gridFunctional t γ ν levels ∧
      ∀ s ∈ Icc 0 t,
        let slope := -(1 / 4) * gridAverage (gridBondProfile B s) (t - s) γ ν levels
          (gridShiftedQuadratic B)
        HasDerivWithinAt F slope (Icc 0 t) s ∧ |slope| ≤ 1

def GridKernelVarianceDerivative : Prop :=
  ∀ (V : Type) [Fintype V] [AddCommGroup V], 2 ≤ Fintype.card V →
    ∀ B T : V → ℝ, IsKernel B → T 0 = 0 → (∀ z, T (-z) = T z) → (∑ z, T z) = 0 →
    ∀ t c γ : ℝ, 0 < t → 0 ≤ c → c ≤ t → 0 ≤ γ →
    ∀ (ν : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels →
    ∀ a b : ℝ, a < b → (∀ u ∈ Icc a b, ∀ z, 0 ≤ (t - c) * (B z + u * T z)) →
      let M (u : ℝ) := gridBondProfile (fun z ↦ B z + u * T z) (t - c)
      ∀ u ∈ Icc a b,
        HasDerivWithinAt (fun v ↦ finiteGridTrial (M v) c γ ν levels)
          (-(t - c) / 4 * gridAverage (M u) c γ ν levels (gridShiftedQuadratic T)) (Icc a b) u

def gridProjectionRate (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then Real.sqrt (x * (1 + Real.log (1 / x))) else 1

def gridProjectionNorm (E : Finset (AddChar V ℂ)) (q : ℝ) (σ τ : Config V) : ℝ :=
  ∑ χ ∈ E, ‖(∑ i, star (χ i) * ((gridSiteOverlap σ τ i - q : ℝ) : ℂ)) /
    (Fintype.card V : ℂ)‖ ^ 2

def GridProjectionEstimate (C : ℝ) (Cα : ℝ → ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [AddCommGroup V], 2 ≤ Fintype.card V →
    ∀ (B : V → ℝ), IsKernel B → ∀ t s c γ : ℝ, 0 < t → 0 ≤ s → 0 < c → c ≤ t → 0 ≤ γ →
    ∀ (ν : OrderParameter) (k : ℕ), 0 < k → (1 + t * Fintype.card V) ≤ (k : ℝ) →
      let levels := (List.range (k + 1)).map (fun j ↦ (j : ℝ) / k)
      IsFiniteGridMinimizer (gridBondProfile B s) c γ ν levels →
      ∀ (E : Finset (AddChar V ℂ)) (α : ℝ), 0 < α → α < 1 / 2 →
        let x := (E.card : ℝ) / (Fintype.card V * c)
        gridAverage (gridBondProfile B s) c γ ν levels (gridProjectionNorm E) ≤
          C * gridProjectionRate x ∧
        C * gridProjectionRate x ≤ Cα α * min 1 (x ^ α)

end Grid

def FiniteCorrelationEven : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Fintype V], ∀ (B : V → ℝ), IsKernel B →
    ∀ t γ : ℝ, 0 < t → 0 ≤ γ → ∀ z, finitePairSquare B t γ (-z) = finitePairSquare B t γ z

def KernelDerivative : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Fintype V], 2 ≤ Fintype.card V →
    ∀ (B : V → ℝ), IsKernel B → ∀ t γ : ℝ, 0 < t → 0 ≤ γ →
      HasDerivAt (fun x ↦ finitePressure B x γ) ((1 - finiteKernelMoment B B t γ) / 4) t ∧
      HasDerivWithinAt (finitePressure B t) ((1 - finiteMeanOverlap B t γ) / 2) (Ici 0) γ ∧
      (∀ (D : V → ℝ), D 0 = 0 → (∀ z, D (-z) = D z) →
        ∀ a b : ℝ, a < b → 0 ∈ Icc a b →
        (∀ x ∈ Icc a b, ∀ z, 0 ≤ t * B z + x * D z) →
        HasDerivWithinAt (fun x ↦ finiteProfilePressure (fun z ↦ t * B z + x * D z) γ)
          (((∑ z, D z) - finiteKernelMoment B D t γ) / 4) (Icc a b) 0) ∧
      (∀ (D D' : V → ℝ), IsKernel D → IsKernel D' → ∀ τ : ℝ, 0 < τ →
        (∀ u ∈ Icc 0 τ, ∀ z, 0 ≤ B z + u * (D' z - D z)) →
        finiteKernelMoment B (fun z ↦ D' z - D z) t γ ≤
          4 / (t * τ) * (finitePressure B t γ -
            finitePressure (fun z ↦ B z + τ * (D' z - D z)) t γ))

def FiniteProfileConcavity : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Fintype V], 2 ≤ Fintype.card V →
    ∀ (A D : V → ℝ) (γ a b : ℝ), 0 ≤ γ →
      (∀ x ∈ Icc a b, ∀ z, 0 ≤ A z + x * D z) →
      ConcaveOn ℝ (Icc a b) (fun x ↦ finiteProfilePressure (fun z ↦ A z + x * D z) γ)

def FiniteFieldConcavity : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Fintype V], 2 ≤ Fintype.card V →
    ∀ (B : V → ℝ), IsKernel B → ∀ t : ℝ, 0 < t →
    ConcaveOn ℝ (Ici 0) (finitePressure B t)

private theorem concaveOn_monomialProfile {V I : Type} [Fintype V] [Fintype I]
    (h : PhysicalHeat) (sites : I → Finset V) (s : Set ℝ) (hs : Convex ℝ s)
    (v : ℝ → I → ℝ) (hdom : ∀ x ∈ s, v x ∈ varianceDomain I)
    (haff : ∀ x y a b : ℝ, a + b = 1 → v (a * x + b * y) = a • v x + b • v y)
    (N : ℝ) (hN : 0 ≤ N) : ConcaveOn ℝ s (fun x ↦ monomialPressure sites (v x) / N) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := (h V I sites).1.2 (hdom x hx) (hdom y hy) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  rw [haff x y a b hab]
  calc
    _ = (a * monomialPressure sites (v x) + b * monomialPressure sites (v y)) / N := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hc hN

theorem finiteProfileConcavity_of_physicalHeat (h : PhysicalHeat) : FiniteProfileConcavity := by
  intro V _ _ _ A D γ l r hγ hA
  let v (x : ℝ) := finiteMonomialVariances (fun z ↦ A z + x * D z) γ
  have hdom (x : ℝ) (hx : x ∈ Icc l r) : v x ∈ varianceDomain (Bond V ⊕ V) := by
    intro i
    cases i with
    | inl e => exact hA x hx _
    | inr x => exact hγ
  have haff (x y a b : ℝ) (hab : a + b = 1) : v (a * x + b * y) = a • v x + b • v y := by
    funext i
    cases i with
    | inl e =>
      simp only [v, finiteMonomialVariances, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [congrArg (fun c : ℝ ↦ c * A (e.val.out.2 - e.val.out.1)) hab]
    | inr i =>
      simp only [v, finiteMonomialVariances, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [congrArg (fun c : ℝ ↦ c * γ) hab]
  exact (concaveOn_monomialProfile h finiteMonomialSites (Icc l r) (convex_Icc l r) v hdom haff
      (Fintype.card V) (Nat.cast_nonneg _)).congr fun x hx ↦
    (finiteProfilePressure_monomial _ γ (hA x hx) hγ).symm

theorem finiteFieldConcavity_of_physicalHeat (h : PhysicalHeat) : FiniteFieldConcavity := by
  intro V _ _ _ B hB t ht
  let A (z : V) := t * B z
  let v := finiteMonomialVariances A
  have hA (z : V) : 0 ≤ A z := mul_nonneg ht.le (hB.1 z)
  have hdom (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : v x ∈ varianceDomain (Bond V ⊕ V) := by
    intro i
    cases i with
    | inl e => exact hA _
    | inr i => exact hx
  have haff (x y a b : ℝ) (hab : a + b = 1) : v (a * x + b * y) = a • v x + b • v y := by
    funext i
    cases i with
    | inl e =>
      simp only [v, finiteMonomialVariances, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [congrArg (fun c : ℝ ↦ c * A (e.val.out.2 - e.val.out.1)) hab]
    | inr i => rfl
  exact (concaveOn_monomialProfile h finiteMonomialSites (Ici 0) (convex_Ici 0) v hdom haff
      (Fintype.card V) (Nat.cast_nonneg _)).congr fun x hx ↦
    (finiteProfilePressure_monomial A x hA hx).symm

def PressureComparison (CI : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t C_low C₁ : ℝ, 0 < t → 0 < C_low → 0 < C₁ → 0 ≤ CI t C_low C₁) ∧
  ∀ (V : Type) [AddCommGroup V] [Fintype V], 2 ≤ Fintype.card V →
    ∀ B D D' : V → ℝ, IsKernel B → IsKernel D → IsKernel D' →
    ∀ t γ e τ C_low C₁ : ℝ, 0 < t → 0 ≤ γ → 0 < e → e ≤ 1 →
      0 < τ → τ ≤ 1 → 0 < C_low → 0 < C₁ →
      let T := fun z ↦ D' z - D z
      (∀ u ∈ Icc 0 τ, ∀ z, 0 ≤ B z + u * T z) →
      (multiplierFraction T (C_low * e) ≤ C₁ * τ * e ^ 3 / (1 + Real.log (1 / e)) ∨
        multiplierFraction T (C_low * e) ≤ C₁ * τ * e ^ 4) →
      |finitePressure (fun z ↦ B z + τ * T z) t γ - finitePressure B t γ| ≤
        CI t C_low C₁ * τ * e ∧
      finiteKernelMoment B D' t γ - finiteKernelMoment B D t γ ≤
        (4 * CI t C_low C₁ / t) * e

def PressureDeficit (Cα : ℝ → ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  (∀ α : ℝ, 0 < α → α < 1 / 2 → 0 ≤ Cα α) ∧
  ∀ (V : Type) [AddCommGroup V] [Fintype V], 2 ≤ Fintype.card V →
    ∀ (B : V → ℝ), IsKernel B → ∀ t γ α : ℝ, 0 < t → 0 ≤ γ → 0 < α → α < 1 / 2 →
      let b := finiteSquaredMass B
      0 ≤ P t γ - finitePressure B t γ ∧
      P t γ - finitePressure B t γ ≤ Cα α * t ^ (1 - α) * b ^ α

def PressureDeficitLogarithmic (C : ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (V : Type) [AddCommGroup V] [Fintype V], 2 ≤ Fintype.card V →
    ∀ (B : V → ℝ), IsKernel B → ∀ t γ : ℝ, 0 < t → 0 ≤ γ →
    let b := finiteSquaredMass B
    P t γ - finitePressure B t γ ≤ C * Real.sqrt (t * b) *
      (1 + max 0 (Real.log (t / b))) ^ (3 / 2 : ℝ)

def SKTangentBound (f : ℝ → ℝ) (x slope : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y →
    0 ≤ f x + (y - x) * slope - f y ∧
    f x + (y - x) * slope - f y ≤ slope * (Real.sqrt y - Real.sqrt x) ^ 2 ∧
    slope * (Real.sqrt y - Real.sqrt x) ^ 2 ≤ slope * (y - x) ^ 2 / x

private theorem convexTangentLowerBound {f : ℝ → ℝ} {s : Set ℝ} {x y b : ℝ}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f b x) :
    f x + (y - x) * b ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hs := hf.le_slope_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field] at hs
    linarith [(le_div_iff₀ (sub_pos.mpr hxy)).1 hs]
  · simp
  · have hs := hf.slope_le_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field] at hs
    linarith [(div_le_iff₀ (sub_pos.mpr hyx)).1 hs]

theorem skTangentBound_of_shapes {f : ℝ → ℝ} {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b)
    (hd : HasDerivAt f b x) (hconc : ConcaveOn ℝ (Ioi 0) f)
    (hconv : ConvexOn ℝ (Ioi 0) (fun s ↦ f (s ^ 2))) : SKTangentBound f x b := by
  intro y hy
  have hupper := convexTangentLowerBound hconc.neg hx hy hd.neg
  simp only [Pi.neg_apply] at hupper
  have hsx := Real.sq_sqrt hx.le
  have hsy := Real.sq_sqrt hy.le
  have hdx : HasDerivAt f b (Real.sqrt x ^ 2) := by simpa only [hsx] using hd
  have hda : HasDerivAt (fun s ↦ f (s ^ 2)) (2 * Real.sqrt x * b) (Real.sqrt x) := by
    have hcomp := hdx.comp (Real.sqrt x) (h := fun s : ℝ ↦ s ^ 2)
      (hasDerivAt_pow 2 (Real.sqrt x))
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_comm b] using hcomp
  have hlower := convexTangentLowerBound hconv (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy) hda
  simp only [hsx, hsy] at hlower
  refine ⟨by linarith, ?_, ?_⟩
  · calc
      _ ≤ (y - x) * b - (Real.sqrt y - Real.sqrt x) * (2 * Real.sqrt x * b) := by linarith
      _ = _ := by
        rw [show y - x = Real.sqrt y ^ 2 - Real.sqrt x ^ 2 by rw [hsx, hsy]]
        ring
  · have hsum : x ≤ (Real.sqrt y + Real.sqrt x) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg x), sq_nonneg (Real.sqrt y)]
    have hdiff : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
      calc
        _ = Real.sqrt y ^ 2 - Real.sqrt x ^ 2 := by ring
        _ = _ := by rw [hsx, hsy]
    apply (le_div_iff₀ hx).2
    calc
      _ ≤ (b * (Real.sqrt y - Real.sqrt x) ^ 2) * (Real.sqrt y + Real.sqrt x) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hb (sq_nonneg _))
      _ = b * ((Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x)) ^ 2 := by ring
      _ = _ := by rw [hdiff]

def SKDerivatives (P : ℝ → ℝ → ℝ) (μ : ℝ → ℝ → OrderParameter) : Prop :=
  ∀ t γ : ℝ, 0 < t → 0 ≤ γ →
    let bondSlope := (1 - overlapMoment (μ t γ) 2) / 4
    let fieldSlope := (1 - overlapMoment (μ t γ) 1) / 2
    HasDerivAt (fun x ↦ P x γ) bondSlope t ∧
    HasDerivWithinAt (P t) fieldSlope (Ici 0) γ ∧
    SKTangentBound (fun x ↦ P x γ) t bondSlope ∧
    (0 < γ → SKTangentBound (P t) γ fieldSlope)

def KernelMoments (Cα : ℝ → ℝ) (μ : ℝ → ℝ → OrderParameter) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Fintype V], 2 ≤ Fintype.card V →
    ∀ B D : V → ℝ, IsKernel B → IsFiniteProbability D →
    ∀ t γ α τ : ℝ, 0 < t → 0 ≤ γ → 0 < α → α < 1 / 2 → 0 < τ → τ ≤ 1 →
      (∀ z, τ * D z / 2 ≤ B z) →
      let C := Cα α * (3 * t / 2) ^ (1 - α)
      let b := finiteSquaredMass B
      (∀ h : ℝ, 0 < h → h ≤ t * τ / 2 →
        |finiteKernelMoment B D t γ - overlapMoment (μ t γ) 2| ≤
          h / t + 4 * (1 + (4 : ℝ) ^ α) * C * b ^ α / h) ∧
      (0 < γ → ∀ h : ℝ, 0 < h → h ≤ γ / 2 →
        |finiteMeanOverlap B t γ - overlapMoment (μ t γ) 1| ≤
          h / γ + 4 * C * b ^ α / h)

theorem compareConcaveSecants {f g : ℝ → ℝ} {x h a b M E₀ E₁ : ℝ}
    (hh : 0 < h) (hc : ConcaveOn ℝ (Icc (x - h) (x + h)) f)
    (hd : HasDerivWithinAt f a (Icc (x - h) (x + h)) x)
    (hleft : |g (x - h) - g x + h * b| ≤ h * M)
    (hright : |g (x + h) - g x - h * b| ≤ h * M)
    (he₀ : |f x - g x| ≤ E₀) (heleft : |f (x - h) - g (x - h)| ≤ E₁)
    (heright : |f (x + h) - g (x + h)| ≤ E₁) :
    |a - b| ≤ M + (E₀ + E₁) / h := by
  have hxc : x ∈ Icc (x - h) (x + h) := ⟨by linarith, by linarith⟩
  have hl : x - h ∈ Icc (x - h) (x + h) := ⟨le_rfl, by linarith⟩
  have hr : x + h ∈ Icc (x - h) (x + h) := ⟨by linarith, le_rfl⟩
  have hfleft := hc.le_slope_of_hasDerivWithinAt hl hxc (by linarith) hd
  have hfright := hc.slope_le_of_hasDerivWithinAt hxc hr (by linarith) hd
  rw [slope_def_field, show x - (x - h) = h by ring] at hfleft
  rw [slope_def_field, show x + h - x = h by ring] at hfright
  have hfleft' := (le_div_iff₀ hh).mp hfleft
  have hfright' := (div_le_iff₀ hh).mp hfright
  refine abs_le.mpr ⟨?_, ?_⟩
  · have H := (abs_le.mp hright).1
    have HX := (abs_le.mp he₀).2
    have HY := (abs_le.mp heright).1
    have hnum : -(E₀ + E₁) ≤ (a - b + M) * h := by linarith
    have hdiv := (div_le_iff₀ hh).mpr hnum
    rw [neg_div] at hdiv
    linarith
  · have H := (abs_le.mp hleft).1
    have HX := (abs_le.mp he₀).2
    have HY := (abs_le.mp heleft).1
    have hnum : (a - b - M) * h ≤ E₀ + E₁ := by linarith
    have hdiv := (le_div_iff₀ hh).mpr hnum
    linarith

theorem SKTangentBound.secantErrors {g : ℝ → ℝ} {x b h : ℝ}
    (ht : SKTangentBound g x b) (hleft : 0 < x - h) (hh : 0 < h) :
    |g (x - h) - g x + h * b| ≤ h * (b * h / x) ∧
    |g (x + h) - g x - h * b| ≤ h * (b * h / x) := by
  have bound (y : ℝ) (hy : 0 < y) :
      |g y - g x - (y - x) * b| ≤ b * (y - x) ^ 2 / x := by
    obtain ⟨hnonneg, h₁, h₂⟩ := ht y hy
    rw [abs_of_nonpos (by linarith : g y - g x - (y - x) * b ≤ 0)]
    linarith [h₁.trans h₂]
  constructor
  · have he := bound (x - h) hleft
    rw [show x - h - x = -h by ring, neg_mul, sub_neg_eq_add, neg_sq] at he
    calc
      _ ≤ b * h ^ 2 / x := he
      _ = _ := by ring
  · have he := bound (x + h) (by linarith)
    rw [show x + h - x = h by ring] at he
    calc
      _ ≤ b * h ^ 2 / x := he
      _ = _ := by ring

private theorem overlapMoment_nonneg (μ : OrderParameter) (k : ℕ) :
    0 ≤ overlapMoment μ k := by
  unfold overlapMoment
  exact integral_nonneg (fun q ↦ pow_nonneg q.property.1 k)

private def normalizedBondProfile {V : Type} (B D : V → ℝ) (t x : ℝ) (z : V) : ℝ :=
  (t * B z + x * D z) / (t + x)

private theorem normalizedBondProfile_bounds {V : Type} [AddCommGroup V] [Fintype V]
    {B D : V → ℝ} (hB : IsKernel B) (hD : IsFiniteProbability D) (hEven : ∀ z, D (-z) = D z)
    {t τ h : ℝ} (ht : 0 < t) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hh : 0 < h)
    (hdom : ∀ z, τ * D z / 2 ≤ B z) (hhτ : h ≤ t * τ / 2) :
    ∀ x ∈ Icc (-h) h,
      0 < t + x ∧
      (∀ z, 0 ≤ t * B z + x * D z) ∧
      IsKernel (normalizedBondProfile B D t x) ∧
      ∀ z, normalizedBondProfile B D t x z ≤ 2 * B z := by
  intro x hx
  have hh₂ : h ≤ t / 2 := by nlinarith
  have htx : 0 < t + x := by linarith [hx.1]
  have hdom' (z : V) : h * D z ≤ t * B z := by
    calc
      _ ≤ (t * τ / 2) * D z := mul_le_mul_of_nonneg_right hhτ (hD.1 z)
      _ = t * (τ * D z / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdom z) ht.le
  have hA (z : V) : 0 ≤ t * B z + x * D z := by
    have hx' := mul_le_mul_of_nonneg_right hx.1 (hD.1 z)
    rw [neg_mul] at hx'
    linarith [hdom' z]
  have hD0 : D 0 = 0 := by
    have hineq := hdom (0 : V)
    rw [hB.2.1] at hineq
    by_contra hd
    have hp := mul_pos hτ (lt_of_le_of_ne (hD.1 0) (Ne.symm hd))
    linarith
  have hsum : (∑ z, B z) = 1 := by
    simpa only [tsum_fintype] using hB.2.2.2.2
  refine ⟨htx, hA, ⟨fun z ↦ div_nonneg (hA z) htx.le, ?_, ?_, (hasSum_fintype _).summable, ?_⟩, ?_⟩
  · simp [normalizedBondProfile, hB.2.1, hD0]
  · intro z
    simp [normalizedBondProfile, hB.2.2.1 z, hEven z]
  · rw [tsum_fintype]
    unfold normalizedBondProfile
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hD.2]
    simp [htx.ne']
  · intro z
    apply (div_le_iff₀ htx).2
    have hz := hB.1 z
    by_cases hx' : 0 ≤ x
    · have hmul := mul_le_mul_of_nonneg_right hx.2 (hD.1 z)
      nlinarith [hdom' z, mul_nonneg hx' hz]
    · have hmul := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx') (hD.1 z)
      have hx'' : 0 ≤ t + 2 * x := by linarith [hx.1]
      nlinarith [mul_nonneg hx'' hz]

private theorem finiteSquaredMass_normalized {V : Type} [AddCommGroup V] [Fintype V]
    {B A : V → ℝ} (hA : ∀ z, 0 ≤ A z) (hAB : ∀ z, A z ≤ 2 * B z) :
    finiteSquaredMass A ≤ 4 * finiteSquaredMass B := by
  unfold finiteSquaredMass
  calc
    _ ≤ ∑ z, (2 * B z) ^ 2 := Finset.sum_le_sum (fun z _ ↦
      pow_le_pow_left₀ (hA z) (hAB z) 2)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z _ ↦ by ring)

private theorem finiteSquaredMass_nonneg {V : Type} [Fintype V] (B : V → ℝ) :
    0 ≤ finiteSquaredMass B :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

private theorem finitePressure_normalizedBondProfile {V : Type} [AddCommGroup V] [Fintype V]
    (B D : V → ℝ) (γ : ℝ) {t x : ℝ} (hx : 0 < t + x) :
    finitePressure (normalizedBondProfile B D t x) (t + x) γ =
      finiteProfilePressure (fun z ↦ t * B z + x * D z) γ := by
  unfold finitePressure
  congr 1
  funext z
  simp [normalizedBondProfile, mul_div_cancel₀, hx.ne']

theorem bondMomentBoundOfEven {Cα : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {μ : ℝ → ℝ → OrderParameter}
    (hderiv : KernelDerivative) (hconc : FiniteProfileConcavity)
    (hdef : PressureDeficit Cα P) (hsk : SKDerivatives P μ)
    {V : Type} [AddCommGroup V] [Fintype V] (hV : 2 ≤ Fintype.card V)
    {B D : V → ℝ} (hB : IsKernel B) (hD : IsFiniteProbability D) (hEven : ∀ z, D (-z) = D z)
    {t γ α τ h : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) (hα : 0 < α) (hα' : α < 1 / 2)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hdom : ∀ z, τ * D z / 2 ≤ B z)
    (hh : 0 < h) (hhτ : h ≤ t * τ / 2) :
    |finiteKernelMoment B D t γ - overlapMoment (μ t γ) 2| ≤
      h / t + 4 * (1 + (4 : ℝ) ^ α) * (Cα α * (3 * t / 2) ^ (1 - α)) *
        (finiteSquaredMass B) ^ α / h := by
  let f (x : ℝ) := finiteProfilePressure (fun z ↦ t * B z + x * D z) γ
  let g (x : ℝ) := P (t + x) γ
  let a := (1 - finiteKernelMoment B D t γ) / 4
  let b := (1 - overlapMoment (μ t γ) 2) / 4
  let C := Cα α * (3 * t / 2) ^ (1 - α)
  let E := C * finiteSquaredMass B ^ α
  have hh₂ : h ≤ t / 2 := by nlinarith
  have hprofile := normalizedBondProfile_bounds hB hD hEven ht hτ hτ' hh hdom hhτ
  have hA : ∀ x ∈ Icc (-h) h, ∀ z, 0 ≤ t * B z + x * D z := fun x hx ↦ (hprofile x hx).2.1
  have hc : ConcaveOn ℝ (Icc (-h) h) f :=
    hconc V hV (fun z ↦ t * B z) D γ (-h) h hγ hA
  have hD0 : D 0 = 0 := by
    have hineq := hdom (0 : V)
    rw [hB.2.1] at hineq
    by_contra hd
    have hp := mul_pos hτ (lt_of_le_of_ne (hD.1 0) (Ne.symm hd))
    linarith
  have hcenter : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have hd : HasDerivWithinAt f a (Icc (-h) h) 0 := by
    simpa only [hD.2] using
      (hderiv V hV B hB t γ ht hγ).2.2.1 D hD0 hEven (-h) h (by linarith) hcenter hA
  obtain ⟨hl, hr⟩ := (hsk t γ ht hγ).2.2.1.secantErrors (by linarith) hh
  have htangent_left : |g (-h) - g 0 + h * b| ≤ h * (b * h / t) := by
    simpa [g, b, sub_eq_add_neg] using hl
  have htangent_right : |g h - g 0 - h * b| ≤ h * (b * h / t) := by
    simpa [g, b] using hr
  have hcα := hdef.1 α hα hα'
  have hpow : ∀ x ∈ Icc (-h) h, (t + x) ^ (1 - α) ≤ (3 * t / 2) ^ (1 - α) := by
    intro x hx
    exact Real.rpow_le_rpow (hprofile x hx).1.le (by linarith [hx.2]) (by linarith)
  have hErrCenter : |f 0 - g 0| ≤ E := by
    have h := hdef.2 V hV B hB t γ α ht hγ hα hα'
    dsimp [f, g]
    simp only [zero_mul, add_zero]
    change |finitePressure B t γ - P t γ| ≤ E
    rw [abs_sub_comm, abs_of_nonneg h.1]
    exact h.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using hpow 0 hcenter) hcα)
      (Real.rpow_nonneg (finiteSquaredMass_nonneg B) α))
  have hErr (x : ℝ) (hx : x ∈ Icc (-h) h) : |f x - g x| ≤ (4 : ℝ) ^ α * E := by
    let A := normalizedBondProfile B D t x
    obtain ⟨htx, _, hAker, hAB⟩ := hprofile x hx
    have h := hdef.2 V hV A hAker (t + x) γ α htx hγ hα hα'
    have hb' := Real.rpow_le_rpow (finiteSquaredMass_nonneg A)
      (finiteSquaredMass_normalized hAker.1 hAB) hα.le
    rw [Real.mul_rpow (by norm_num) (finiteSquaredMass_nonneg B)] at hb'
    change |finiteProfilePressure (fun z ↦ t * B z + x * D z) γ - P (t + x) γ| ≤ _
    rw [← finitePressure_normalizedBondProfile B D γ htx, abs_sub_comm, abs_of_nonneg h.1]
    calc
      _ ≤ Cα α * (t + x) ^ (1 - α) * finiteSquaredMass A ^ α := h.2
      _ ≤ C * ((4 : ℝ) ^ α * finiteSquaredMass B ^ α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hpow x hx) hcα) hb'
          (Real.rpow_nonneg (finiteSquaredMass_nonneg A) α)
          (mul_nonneg hcα (Real.rpow_nonneg (by linarith) _))
      _ = _ := by dsimp [E]; ring
  have hneg : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hpos : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  have hsec : |a - b| ≤ b * h / t + (E + (4 : ℝ) ^ α * E) / h := by
    apply compareConcaveSecants (x := 0) hh
    · simpa only [zero_sub, zero_add] using hc
    · simpa only [zero_sub, zero_add] using hd
    · simpa only [zero_sub] using htangent_left
    · simpa only [zero_add] using htangent_right
    · exact hErrCenter
    · simpa only [zero_sub] using hErr (-h) hneg
    · simpa only [zero_add] using hErr h hpos
  have hscale : |finiteKernelMoment B D t γ - overlapMoment (μ t γ) 2| = 4 * |a - b| := by
    rw [abs_sub_comm, ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), ← abs_mul]
    congr 1
    dsimp [a, b]
    ring
  have hb : 4 * b ≤ 1 := by dsimp [b]; linarith [overlapMoment_nonneg (μ t γ) 2]
  calc
    _ = 4 * |a - b| := hscale
    _ ≤ 4 * (b * h / t + (E + (4 : ℝ) ^ α * E) / h) :=
      mul_le_mul_of_nonneg_left hsec (by norm_num)
    _ = (4 * b) * (h / t) + 4 * (1 + (4 : ℝ) ^ α) * E / h := by ring
    _ ≤ h / t + 4 * (1 + (4 : ℝ) ^ α) * E / h :=
      add_le_add (by simpa using mul_le_mul_of_nonneg_right hb (div_nonneg hh.le ht.le)) le_rfl
    _ = _ := by dsimp [E, C]; ring

theorem fieldMomentBound {Cα : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {μ : ℝ → ℝ → OrderParameter}
    (hderiv : KernelDerivative) (hconc : FiniteFieldConcavity)
    (hdef : PressureDeficit Cα P) (hsk : SKDerivatives P μ)
    {V : Type} [AddCommGroup V] [Fintype V] (hV : 2 ≤ Fintype.card V)
    {B : V → ℝ} (hB : IsKernel B) {t γ α h : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    (hα : 0 < α) (hα' : α < 1 / 2) (hh : 0 < h) (hhγ : h ≤ γ / 2) :
    |finiteMeanOverlap B t γ - overlapMoment (μ t γ) 1| ≤
      h / γ + 4 * (Cα α * (3 * t / 2) ^ (1 - α)) * (finiteSquaredMass B) ^ α / h := by
  let a := (1 - finiteMeanOverlap B t γ) / 2
  let b := (1 - overlapMoment (μ t γ) 1) / 2
  let E := (Cα α * (3 * t / 2) ^ (1 - α)) * (finiteSquaredMass B) ^ α
  have hsub : Icc (γ - h) (γ + h) ⊆ Ici (0 : ℝ) := by
    intro y hy
    exact le_trans (by linarith) hy.1
  have hd := (hderiv V hV B hB t γ ht hγ.le).2.1.mono hsub
  have hc := (hconc V hV B hB t ht).subset hsub (convex_Icc _ _)
  have hs := (hsk t γ ht hγ.le).2.2.2 hγ
  obtain ⟨hleft, hright⟩ := hs.secantErrors (by linarith) hh
  have herr (y : ℝ) (hy : 0 ≤ y) : |finitePressure B t y - P t y| ≤ E := by
    have hd := hdef.2 V hV B hB t y α ht hy hα hα'
    have hs : 0 ≤ (finiteSquaredMass B) ^ α :=
      Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) _
    have hg := Real.rpow_le_rpow ht.le (by linarith : t ≤ 3 * t / 2)
      (by linarith : 0 ≤ 1 - α)
    rw [abs_sub_comm, abs_of_nonneg hd.1]
    exact hd.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (hdef.1 α hα hα')) hs)
  have hsec : |a - b| ≤ b * h / γ + (E + E) / h :=
    compareConcaveSecants hh hc hd hleft hright (herr γ hγ.le) (herr (γ - h) (by linarith))
      (herr (γ + h) (by linarith))
  have hscale : |finiteMeanOverlap B t γ - overlapMoment (μ t γ) 1| = 2 * |a - b| := by
    rw [abs_sub_comm, ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul]
    congr 1
    dsimp [a, b]
    ring
  have hb : 2 * b ≤ 1 := by dsimp [b]; linarith [overlapMoment_nonneg (μ t γ) 1]
  calc
    _ = 2 * |a - b| := hscale
    _ ≤ 2 * (b * h / γ + (E + E) / h) := mul_le_mul_of_nonneg_left hsec (by norm_num)
    _ = (2 * b) * (h / γ) + 4 * E / h := by ring
    _ ≤ h / γ + 4 * E / h := by
      have hb' := mul_le_mul_of_nonneg_right hb (div_nonneg hh.le hγ.le)
      linarith
    _ = _ := by dsimp [E]; ring

private def symmetrizeFinite {V : Type} [AddCommGroup V] (D : V → ℝ) (z : V) : ℝ :=
  (D z + D (-z)) / 2

private theorem symmetrizeFinite_probability {V : Type} [AddCommGroup V] [Fintype V]
    {D : V → ℝ} (hD : IsFiniteProbability D) : IsFiniteProbability (symmetrizeFinite D) := by
  refine ⟨fun z ↦ div_nonneg (add_nonneg (hD.1 z) (hD.1 (-z))) (by norm_num), ?_⟩
  have hreindex : (∑ z, D (-z)) = ∑ z, D z :=
    Fintype.sum_equiv (Equiv.neg V) _ _ (fun _ ↦ rfl)
  unfold symmetrizeFinite
  rw [← Finset.sum_div, Finset.sum_add_distrib, hreindex, hD.2]
  norm_num

private theorem finiteKernelMoment_symmetrize {V : Type} [AddCommGroup V] [Fintype V]
    {B D : V → ℝ} {t γ : ℝ} (hEven : ∀ z, finitePairSquare B t γ (-z) = finitePairSquare B t γ z) :
    finiteKernelMoment B (symmetrizeFinite D) t γ = finiteKernelMoment B D t γ := by
  have hreindex : (∑ z, D (-z) * finitePairSquare B t γ z) =
      ∑ z, D z * finitePairSquare B t γ z :=
    Fintype.sum_equiv (Equiv.neg V) _ _ (fun z ↦ by rw [Equiv.neg_apply, hEven])
  unfold finiteKernelMoment symmetrizeFinite
  simp only [div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib, hreindex]
  ring

theorem kernelMoments_of_pressure {Cα : ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    {μ : ℝ → ℝ → OrderParameter} (hderiv : KernelDerivative)
    (hbond : FiniteProfileConcavity) (hfield : FiniteFieldConcavity) (heven : FiniteCorrelationEven)
    (hdef : PressureDeficit Cα P) (hsk : SKDerivatives P μ) : KernelMoments Cα μ := by
  intro V _ _ hV B D hB hD t γ α τ ht hγ hα hα' hτ hτ' hdom
  constructor
  · intro h hh hhτ
    have hDEven : ∀ z, symmetrizeFinite D (-z) = symmetrizeFinite D z := by
      intro z
      simp [symmetrizeFinite, add_comm]
    have hdom' : ∀ z, τ * symmetrizeFinite D z / 2 ≤ B z := by
      intro z
      have hneg := hdom (-z)
      rw [hB.2.2.1 z] at hneg
      dsimp [symmetrizeFinite]
      linarith [hdom z]
    have hb := bondMomentBoundOfEven hderiv hbond hdef hsk hV hB
      (symmetrizeFinite_probability hD) hDEven ht hγ hα hα' hτ hτ' hdom' hh hhτ
    rw [finiteKernelMoment_symmetrize (heven V B hB t γ ht hγ)] at hb
    exact hb
  · intro hγ' h hh hhγ
    exact fieldMomentBound hderiv hfield hdef hsk hV hB ht hγ' hα hα' hh hhγ

end

end SpinGlass
