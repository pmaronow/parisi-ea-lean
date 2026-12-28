-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.CriterionFields
public import Parisi.Vendor.Volume.SpinGlassOrder.LatticeTransfer

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

private theorem torusExponent_eq_finiteExponent {d n : ℕ} (ω : Disorder (Torus d n))
    (σ : Config (Torus d n)) : torusExponent ω σ = finiteExponent ω σ := by
  unfold torusExponent finiteExponent
  apply congrArg₂ (· + ·)
  all_goals
    apply Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
    intro _ _
    rfl

theorem integral_repeatedGibbs {d n : ℕ} (ω : Disorder (Torus d n))
    (f : Config (Lattice d) → ℝ) :
    (∫ σ, f σ ∂((repeatedGibbs ω : State (Lattice d)) : Measure _)) =
      finiteGibbsMean ω (fun σ => f (fun y => σ (residue n y))) := by
  let w (σ : Config (Torus d n)) := ENNReal.ofReal (Real.exp (torusExponent ω σ))
  let r (σ : Config (Torus d n)) : Config (Lattice d) := fun x => σ (residue n x)
  have hm : ((repeatedGibbs ω : State (Lattice d)) : Measure _) =
      (∑ σ, w σ)⁻¹ • ∑ σ, w σ • Measure.dirac (r σ) := by
    ext1 A hA
    rw [repeatedGibbs_apply _ A hA]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    rfl
  have hi (σ : Config (Torus d n)) : Integrable f (w σ • Measure.dirac (r σ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [hm, integral_smul_measure, integral_finsetSum_measure (fun σ _ => hi σ)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, smul_eq_mul]
  have hw : (∑ σ, w σ).toReal = finitePartition ω := by
    simp only [w, torusExponent_eq_finiteExponent, finitePartition]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _))]
    exact Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
  rw [hw]
  unfold finiteGibbsMean
  simp only [w, r, ENNReal.toReal_ofReal (Real.exp_nonneg _), torusExponent_eq_finiteExponent, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)

theorem finiteMeanOverlap_eq_lift {d n : ℕ} (B : Torus d n → ℝ) (t γ : ℝ) :
    finiteMeanOverlap B t γ = meanOverlap (liftedTorusLaw B t γ) := by
  unfold meanOverlap finiteMeanOverlap
  change _ = ∫ x, (magnetization x.2 0) ^ 2 ∂torusJointLaw B t γ
  have hf : StronglyMeasurable (fun x : DisorderState d => (magnetization x.2 0) ^ 2) :=
    (((magnetization_stronglyMeasurable (0 : Lattice d)).measurable.comp measurable_snd).pow_const 2).stronglyMeasurable
  rw [torusJointLaw, integral_map torusJointLaw_map_measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  unfold magnetization
  rw [integral_repeatedGibbs]
  rfl

theorem finitePairSquare_eq_lift {d n : ℕ} (B : Torus d n → ℝ) (t γ : ℝ) (z : Lattice d) :
    finitePairSquare B t γ (residue n z) = fullCorrelation (liftedTorusLaw B t γ) z := by
  unfold fullCorrelation finitePairSquare
  change _ = ∫ x, (twoPoint x.2 0 z) ^ 2 ∂torusJointLaw B t γ
  have hf : StronglyMeasurable (fun x : DisorderState d => (twoPoint x.2 0 z) ^ 2) :=
    (((twoPoint_stronglyMeasurable (0 : Lattice d) z).measurable.comp measurable_snd).pow_const 2).stronglyMeasurable
  rw [torusJointLaw, integral_map torusJointLaw_map_measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  unfold twoPoint
  rw [integral_repeatedGibbs]
  rfl

private theorem sum_fullCorrelation {d : ℕ} {D : Lattice d → ℝ} {s : Finset (Lattice d)}
    (hs : Function.support D ⊆ ↑s) (L : JointLaw d) :
    (∑' z, D z * fullCorrelation L z) = ∑ z ∈ s, D z * fullCorrelation L z := by
  apply tsum_eq_sum
  intro z hz
  have h0 : D z = 0 := not_not.mp (fun hz' => hz (hs hz'))
  simp [h0]

theorem finiteKernelMoment_eq_lift {d n : ℕ} (B : Torus d n → ℝ) (t γ : ℝ)
    {D : Lattice d → ℝ} (hD : (Function.support D).Finite) :
    finiteKernelMoment B (reduceDisplacements n D) t γ =
      ∑' z, D z * fullCorrelation (liftedTorusLaw B t γ) z := by
  classical
  let s := hD.toFinset
  have hs : Function.support D ⊆ ↑s := by simp [s]
  rw [sum_fullCorrelation hs]
  simp only [finiteKernelMoment, reduceDisplacements_eq_sum n D s hs, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [eq_comm, finitePairSquare_eq_lift]

theorem finiteMomentTransfer {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ} : FiniteMomentTransfer K t γ := by
  constructor
  · intro Ks _ j L hL D hD
    classical
    let s := hD.toFinset
    have hs : Function.support D ⊆ ↑s := by simp [s]
    simp_rw [finiteKernelMoment_eq_lift _ _ _ hD, sum_fullCorrelation hs]
    apply tendsto_finsetSum
    intro z _
    let test : BoundedContinuousFunction (State (Lattice d)) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun Γ => (twoPoint Γ 0 z)^2,
        (twoPoint_continuous 0 z).pow 2⟩
    exact (hL.2 (test.compContinuous ⟨Prod.snd, continuous_snd⟩)).const_mul _
  · intro Ks _ j L hL
    simp_rw [finiteMeanOverlap_eq_lift]
    let test : BoundedContinuousFunction (State (Lattice d)) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun Γ => (magnetization Γ 0)^2,
        (magnetization_continuous 0).pow 2⟩
    exact hL.2 (test.compContinuous ⟨Prod.snd, continuous_snd⟩)

end
end SpinGlass
