module
public import Parisi.AuxPath.Statements.Aggregate

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.AuxPath.Proofs
open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma markedAverage_finset_sum {ι : Type*} (p : Parameters) (K : Mat d L) (a : Vec d L)
    (B : Finset (Torus d L)) (s : Finset ι) (F : ι → Test d L)
    (hI : ∀ i ∈ s, ∀ e : Env d L,
      Integrable (F i) (replicas ((auxSpin p K a).conditionPlus B e)).toMeasure)
    (hO : ∀ i ∈ s, Integrable (fun e : Env d L =>
      ∫ σ, F i σ ∂(replicas ((auxSpin p K a).conditionPlus B e)).toMeasure) (ambient d L)) :
    markedAverage p K a B (fun _ σ => ∑ i ∈ s, F i σ) =
      ∑ i ∈ s, markedAverage p K a B (fun _ => F i) := by
  unfold markedAverage
  have inner : ∀ e : Env d L,
      ∫ σ, ∑ i ∈ s, F i σ ∂(replicas ((auxSpin p K a).conditionPlus B e)).toMeasure =
        ∑ i ∈ s, ∫ σ, F i σ ∂(replicas ((auxSpin p K a).conditionPlus B e)).toMeasure :=
    fun e => integral_finsetSum s (fun i hi => hI i hi e)
  simp only [inner]
  exact integral_finsetSum s (fun i hi => hO i hi)

private lemma expect_finset_sum {ι : Type*} (p : Parameters) (s : Finset ι) (F : ι → Test d L)
    (hI : ∀ i ∈ s, ∀ e : Env d L,
      Integrable (F i) (replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure)
    (hO : ∀ i ∈ s, Integrable (fun e : Env d L =>
      ∫ σ, F i σ ∂(replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure)
        (ambient d L)) :
    expect p .auxiliary ∅ (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, expect p .auxiliary ∅ (F i) :=
  markedAverage_finset_sum p (torusK d L) (amp d L .auxiliary ∅) ∅ s F hI hO

private lemma expect_const_mul (p : Parameters) (c : ℝ) (F : Test d L) :
    expect p .auxiliary ∅ (fun σ => c * F σ) = c * expect p .auxiliary ∅ F := by
  unfold expect markedAverage
  simp only [integral_const_mul]

public theorem auxPathReplicaSum : Parisi.auxPathReplicaSumStatement := by
  intro hInt hProj hAux hRep p d L hSpec
  have hP : ∀ (d : Dim) (L : Side), SpectrumFacts d L → ∀ v : Vec d L,
      sizeSq (act (centered d L) v) = ∑ x, ∑ y, centered d L x y * (v x * v y) := hProj

  have hI : ∀ (x y : Torus d L) (e : Env d L),
      Integrable (fun σ : Config d L => u σ 0 1 x * u σ 0 1 y)
        (replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure :=
    fun x y e => ((hInt hAux hRep p d L x y).1) e
  have hO : ∀ (x y : Torus d L),
      Integrable (fun e : Env d L => ∫ σ : Config d L, u σ 0 1 x * u σ 0 1 y ∂
        (replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure)
        (ambient d L) :=
    fun x y => (hInt hAux hRep p d L x y).2

  have hpt : (fun σ : Config d L => sizeSq (act (centered d L) (u σ 0 1))) =
      fun σ => ∑ x, ∑ y, centered d L x y * (u σ 0 1 x * u σ 0 1 y) :=
    funext fun σ => hP d L hSpec (u σ 0 1)

  have hstep1 : expect p .auxiliary ∅ (fun σ => ∑ x, ∑ y, centered d L x y * (u σ 0 1 x * u σ 0 1 y)) =
      ∑ x, expect p .auxiliary ∅ (fun σ => ∑ y, centered d L x y * (u σ 0 1 x * u σ 0 1 y)) :=
    expect_finset_sum p Finset.univ (fun x σ => ∑ y, centered d L x y * (u σ 0 1 x * u σ 0 1 y))
      (fun x _ e => integrable_finsetSum Finset.univ
        (fun y _ => (hI x y e).const_mul (centered d L x y)))
      (fun x _ => by
        have heq : (fun e : Env d L => ∫ σ : Config d L,
            ∑ y, centered d L x y * (u σ 0 1 x * u σ 0 1 y) ∂
              (replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure) =
            fun e => ∑ y, centered d L x y * ∫ σ : Config d L, u σ 0 1 x * u σ 0 1 y ∂
              (replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure := by
          funext e
          rw [integral_finsetSum Finset.univ (fun y _ => (hI x y e).const_mul (centered d L x y))]
          exact Finset.sum_congr rfl (fun y _ => integral_const_mul _ _)
        rw [heq]
        exact integrable_finsetSum Finset.univ (fun y _ => (hO x y).const_mul (centered d L x y)))

  have hstep2 : ∀ x : Torus d L,
      expect p .auxiliary ∅ (fun σ => ∑ y, centered d L x y * (u σ 0 1 x * u σ 0 1 y)) =
        ∑ y, expect p .auxiliary ∅ (fun σ => centered d L x y * (u σ 0 1 x * u σ 0 1 y)) := by
    intro x
    refine expect_finset_sum p Finset.univ
      (fun y σ => centered d L x y * (u σ 0 1 x * u σ 0 1 y)) ?_ ?_
    · exact fun y _ e => (hI x y e).const_mul (centered d L x y)
    · intro y _
      have heq : (fun e : Env d L => ∫ σ : Config d L,
            centered d L x y * (u σ 0 1 x * u σ 0 1 y) ∂
              (replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure) =
            fun e => centered d L x y * ∫ σ : Config d L, u σ 0 1 x * u σ 0 1 y ∂
              (replicas ((auxSpin p (torusK d L) (amp d L .auxiliary ∅)).conditionPlus ∅ e)).toMeasure :=
        funext fun e => integral_const_mul _ _
      rw [heq]
      exact (hO x y).const_mul (centered d L x y)
  rw [hpt, hstep1]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hstep2 x]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  exact expect_const_mul p _ _

end Parisi.AuxPath.Proofs
