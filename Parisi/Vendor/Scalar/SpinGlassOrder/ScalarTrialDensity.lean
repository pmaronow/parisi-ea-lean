-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.External
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private abbrev Overlap := Set.Icc (0 : ℝ) 1

def trialFloorIndex (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℕ :=
  Nat.floor (((n : ℝ) + 1) * x.val)

private theorem trialFloorIndex_le (n : ℕ) (x : Overlap) : trialFloorIndex n x ≤ n + 1 := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_add, Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity) x.property.2

def roundScalarOverlap (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(trialFloorIndex n x : ℝ) / ((n : ℝ) + 1), by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast trialFloorIndex_le n x⟩

private theorem roundScalarOverlap_measurable (n : ℕ) : Measurable (roundScalarOverlap n) := by
  apply Measurable.subtype_mk
  exact (measurable_from_nat.comp
    (measurable_const.mul measurable_subtype_coe).nat_floor).div_const _

private theorem roundScalarOverlap_distance (n : ℕ) (x : Overlap) :
    0 ≤ (x : ℝ) - (roundScalarOverlap n x : ℝ) ∧
      (x : ℝ) - (roundScalarOverlap n x : ℝ) < 1 / ((n : ℝ) + 1) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hfloor : (trialFloorIndex n x : ℝ) ≤ ((n : ℝ) + 1) * x.val :=
    Nat.floor_le (mul_nonneg hpos.le x.property.1)
  have hsucc : ((n : ℝ) + 1) * x.val < (trialFloorIndex n x : ℝ) + 1 := Nat.lt_floor_add_one _
  change 0 ≤ x.val - (trialFloorIndex n x : ℝ) / ((n : ℝ) + 1) ∧
    x.val - (trialFloorIndex n x : ℝ) / ((n : ℝ) + 1) < 1 / ((n : ℝ) + 1)
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hfloor))
  · calc
      x.val - (trialFloorIndex n x : ℝ) / ((n : ℝ) + 1) =
          (((n : ℝ) + 1) * x.val - trialFloorIndex n x) / ((n : ℝ) + 1) := by
        field_simp
      _ < 1 / ((n : ℝ) + 1) :=
        div_lt_div_of_pos_right (by linarith) hpos

private theorem roundScalarOverlap_tendsto (x : Overlap) :
    Tendsto (fun n => roundScalarOverlap n x) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  have hd : Tendsto (fun n => (x : ℝ) - (roundScalarOverlap n x : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (roundScalarOverlap_distance n x).1)
      (fun n => (roundScalarOverlap_distance n x).2.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := x.val)).sub hd

def scalarTrialNodes (n : ℕ) : List ℝ :=
  (List.range (n + 2)).map (fun k : ℕ => (k : ℝ) / ((n : ℝ) + 1))

def scalarTrialApproximation (μ : OrderParameter) (n : ℕ) : OrderParameter :=
  μ.map (roundScalarOverlap n)

theorem scalarTrialApproximation_isTrialGrid (μ : OrderParameter) (n : ℕ) :
    IsTrialGrid (scalarTrialApproximation μ n) (scalarTrialNodes n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [scalarTrialNodes, List.head?_range]
  · have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [scalarTrialNodes, List.getLast?_range, hne]
  · rw [scalarTrialNodes, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {_ _} h =>
      div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  · rw [scalarTrialApproximation, ProbabilityMeasure.toMeasure_map]
    have hm : MeasurableSet {q : Overlap | q.val ∈ scalarTrialNodes n} := by
      simpa only [Set.preimage, Finset.mem_coe, List.mem_toFinset] using
        ((scalarTrialNodes n).toFinset.finite_toSet.measurableSet).preimage measurable_subtype_coe
    apply (ae_map_iff (roundScalarOverlap_measurable n).aemeasurable hm).2
    exact Eventually.of_forall fun x => List.mem_map.mpr
      ⟨trialFloorIndex n x, List.mem_range.mpr (Nat.lt_succ_of_le (trialFloorIndex_le n x)), rfl⟩

theorem scalarTrialApproximation_finiteSupport (μ : OrderParameter) (n : ℕ) :
    (scalarTrialApproximation μ n : Measure (Set.Icc (0 : ℝ) 1)).support.Finite := by
  let T : Set Overlap := {q | q.val ∈ scalarTrialNodes n}
  have hfinite : T.Finite := by
    have hinj : Set.InjOn (Subtype.val : Overlap → ℝ)
        (Subtype.val ⁻¹' ((scalarTrialNodes n).toFinset : Set ℝ)) := Subtype.val_injective.injOn
    simpa only [T, Set.preimage, Finset.mem_coe, List.mem_toFinset] using
      Set.Finite.preimage hinj (scalarTrialNodes n).toFinset.finite_toSet
  exact hfinite.subset (Measure.support_subset_of_isClosed hfinite.isClosed
    ((scalarTrialApproximation_isTrialGrid μ n).2.2.2))

theorem scalarTrialApproximation_tendsto (μ : OrderParameter) :
    Tendsto (scalarTrialApproximation μ) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmap (n : ℕ) :
      (∫ x, f x ∂(scalarTrialApproximation μ n : Measure Overlap)) =
        ∫ x, f (roundScalarOverlap n x) ∂(μ : Measure Overlap) := by
    rw [scalarTrialApproximation, ProbabilityMeasure.toMeasure_map]
    exact integral_map (roundScalarOverlap_measurable n).aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  simp only [hmap]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (roundScalarOverlap_measurable n)).aestronglyMeasurable)
    (integrable_const ‖f‖) (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (Eventually.of_forall fun x => (f.continuous.tendsto x).comp (roundScalarOverlap_tendsto x))

theorem fixedFieldGridExtension_unique {t : ℝ} {U V : OrderParameter → ℝ → ℝ}
    (hU : IsFixedFieldGridExtension t U) (hV : IsFixedFieldGridExtension t V) :
    U = V := by
  funext μ x
  have hμ := scalarTrialApproximation_tendsto μ
  apply tendsto_nhds_unique ((hU.1 x).continuousAt.tendsto.comp hμ)
  apply ((hV.1 x).continuousAt.tendsto.comp hμ).congr'
  apply Eventually.of_forall
  intro n
  have hGrid := scalarTrialApproximation_isTrialGrid μ n
  exact (hV.2 _ _ hGrid x).trans (hU.2 _ _ hGrid x).symm

theorem parisiFunctional_unique_of_grid {t γ : ℝ} {F G : OrderParameter → ℝ}
    (hF : IsParisiFunctional t γ F) (hG : IsParisiFunctional t γ G) : F = G := by
  funext μ
  have hμ := scalarTrialApproximation_tendsto μ
  apply tendsto_nhds_unique (hF.1.continuousAt.tendsto.comp hμ)
  apply (hG.1.continuousAt.tendsto.comp hμ).congr'
  apply Eventually.of_forall
  intro n
  have hGrid := scalarTrialApproximation_isTrialGrid μ n
  exact (hG.2 _ _ hGrid).trans (hF.2 _ _ hGrid).symm

theorem parisiFunctional_has_minimum {t γ : ℝ} {Φ : OrderParameter → ℝ}
    (hΦ : IsParisiFunctional t γ Φ) : ∃ μ, IsParisiMinimizer Φ μ := by
  let p : OrderParameter := (Measure.dirac (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)).toProbabilityMeasure
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_isMinOn (show (univ : Set OrderParameter).Nonempty from
    ⟨p, mem_univ p⟩) hΦ.1.continuousOn
  exact ⟨μ, fun η => hμ (mem_univ η)⟩

def averagedScalarFunctional (t γ : ℝ) (U : OrderParameter → ℝ → ℝ) (η : OrderParameter) : ℝ :=
  (∫ z, U η (Real.sqrt γ * z) ∂standardNormal) - t / 4 * (1 - overlapMoment η 2)

structure ScalarGridConstruction (t : ℝ) (U : OrderParameter → ℝ → ℝ) : Prop where
  fixedField : IsFixedFieldGridExtension t U
  integrable : ∀ γ η, Integrable (fun z => U η (Real.sqrt γ * z)) standardNormal
  averaged : ∀ γ, 0 ≤ γ → IsParisiFunctional t γ (averagedScalarFunctional t γ U)

theorem ScalarGridConstruction.toResults {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    (h : ScalarGridConstruction t U) : ScalarGridResults t U where
  fixedField := h.fixedField
  integrable := h.integrable
  extension := fun γ hγ => ⟨_, h.averaged γ hγ, fun _ hΦ => parisiFunctional_unique_of_grid hΦ (h.averaged γ hγ)⟩
  average := fun γ _ hγ hΦ η => congrFun (parisiFunctional_unique_of_grid hΦ (h.averaged γ hγ)) η
  attains := fun _ _ _ hΦ => parisiFunctional_has_minimum hΦ

end
end SpinGlass
