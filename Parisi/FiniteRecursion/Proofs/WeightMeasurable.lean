module
public import Parisi.FiniteRecursion.Statements.Experiment

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Parisi.Cascade

variable {r : ℕ}

theorem jump_aux_measurable (a b : ℕ) :
    Measurable fun e : Cloud =>
      if b < (e a).1 then ENNReal.ofReal (max ((e a).2 b) 0) else 0 := by
  have h1 : Measurable fun e : Cloud => e a := measurable_pi_apply a
  have h2 : Measurable fun e : Cloud => (e a).1 := measurable_fst.comp h1
  have h3 : Measurable fun e : Cloud => (e a).2 b :=
    (measurable_pi_apply b).comp (measurable_snd.comp h1)
  refine Measurable.ite ?_
    (ENNReal.measurable_ofReal.comp (h3.max measurable_const)) measurable_const
  exact measurableSet_lt measurable_const h2

theorem jump_measurable (j : ℕ) : Measurable fun e : Cloud => jump e j :=
  jump_aux_measurable (Nat.unpair j).1 (Nat.unpair j).2

theorem leafMass_measurable (m : Fin r → ℝ) (α : Branches r) :
    Measurable fun ω : Forest r => leafMass m ω α := by
  show Measurable fun ω : Forest r => ∏ i, jump (ω i (parentPath α i)) (α i)
  refine Finset.measurable_prod Finset.univ (fun i _ => ?_)
  exact (jump_measurable (α i)).comp
    ((measurable_pi_apply (parentPath α i)).comp (measurable_pi_apply i))

theorem totalMass_measurable (m : Fin r → ℝ) : Measurable (totalMass m) := by
  show Measurable fun ω : Forest r => ∑' α, leafMass m ω α
  exact Measurable.tsum (fun α => leafMass_measurable m α)

theorem weights_singleton (m : Fin r → ℝ) (ω : Forest r) (α : Branches r) :
    ((weights m ω : Law (Branches r)) : Measure (Branches r)) {α} =
      if totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞ then
        leafMass m ω α * (totalMass m ω)⁻¹
      else ((diracProba (fun _ => 0) : Law (Branches r)) : Measure (Branches r)) {α} := by
  unfold weights
  split_ifs with h
  · have h1 : ∑' β, leafMass m ω β ≠ 0 := h.1
    have h2 : ∑' β, leafMass m ω β ≠ ∞ := h.2
    show (PMF.normalize (leafMass m ω) h1 h2).toMeasure {α} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton α)]
    rfl
  all_goals rfl

theorem weights_singleton_measurable (m : Fin r → ℝ) (α : Branches r) :
    Measurable fun ω : Forest r => ((weights m ω : Law (Branches r)) : Measure (Branches r)) {α} := by
  have hT := totalMass_measurable m
  have hset : MeasurableSet {ω : Forest r | totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞} :=
    (hT (measurableSet_singleton 0)).compl.inter (hT (measurableSet_singleton ∞)).compl
  have hfun : (fun ω : Forest r => ((weights m ω : Law (Branches r)) : Measure (Branches r)) {α})
      = fun ω : Forest r =>
          if totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞ then
            leafMass m ω α * (totalMass m ω)⁻¹
          else ((diracProba (fun _ => 0) : Law (Branches r)) : Measure (Branches r)) {α} :=
    funext fun ω => weights_singleton m ω α
  rw [hfun]
  exact Measurable.ite hset ((leafMass_measurable m α).mul hT.inv) measurable_const

theorem weights_coe_measurable (m : Fin r → ℝ) :
    Measurable fun ω : Forest r => ((weights m ω : Law (Branches r)) : Measure (Branches r)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  show Measurable fun ω : Forest r => ((weights m ω : Law (Branches r)) : Measure (Branches r)) s
  have hterm : ∀ α : Branches r,
      Measurable fun ω : Forest r =>
        s.indicator (fun β => ((weights m ω : Law (Branches r)) : Measure (Branches r)) {β}) α := by
    intro α
    by_cases hα : α ∈ s
    · simp only [Set.indicator_of_mem hα]
      exact weights_singleton_measurable m α
    · simp only [Set.indicator_of_notMem hα]
      exact measurable_const
  have heq : (fun ω : Forest r => ((weights m ω : Law (Branches r)) : Measure (Branches r)) s)
      = fun ω : Forest r =>
          ∑' α, s.indicator (fun β => ((weights m ω : Law (Branches r)) : Measure (Branches r)) {β}) α :=
    funext fun ω => (Measure.tsum_indicator_apply_singleton _ s hs).symm
  rw [heq]
  exact Measurable.tsum hterm

theorem weights_measurable (m : Fin r → ℝ) : Measurable (weights m) :=
  (weights_coe_measurable m).subtype_mk

public theorem WeightMeasurable : Parisi.FiniteRecursion.WeightMeasurableStatement := by
  unfold Parisi.FiniteRecursion.WeightMeasurableStatement
  intro r m
  exact weights_measurable m

end Parisi.FiniteRecursion.Proofs
