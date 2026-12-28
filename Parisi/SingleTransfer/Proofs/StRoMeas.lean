module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set
open Spatial Local Contracts Parisi.ST

variable {d : Dim} {L : Side}

private lemma stRoMeas_rot (Z : Finset (Col d L)) (u : ℝ) :
    Measurable (fun x : W d L × W d L => rot Z u x.1 x.2) := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun x : W d L × W d L => x.1 i := (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable fun x : W d L × W d L => x.2 i := (measurable_pi_apply i).comp measurable_snd
  by_cases h : i ∈ Z
  · simp only [rot, h, ↓reduceIte]
    exact (measurable_const.mul h1).add (measurable_const.mul h2)
  · simp only [rot, h, ↓reduceIte]
    exact h1

private lemma stRoMeas_companion (Z : Finset (Col d L)) (u : ℝ) :
    Measurable (fun x : W d L × W d L => companion Z u x.1 x.2) := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun x : W d L × W d L => x.1 i := (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable fun x : W d L × W d L => x.2 i := (measurable_pi_apply i).comp measurable_snd
  by_cases h : i ∈ Z
  · simp only [companion, h, ↓reduceIte]
    exact (measurable_const.mul h1).sub (measurable_const.mul h2)
  · simp only [companion, h, ↓reduceIte]
    exact h2

private lemma stRoMeas_lin {I : Type} [Fintype I] (a : I → ℝ) :
    Measurable (fun y : I → ℝ => lin a y) := by
  unfold lin
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

private lemma stRoMeas_sum {α S : Type} [MeasurableSpace α] [Fintype S]
    (F : S → α → ℝ) (hF : ∀ s, Measurable (F s)) :
    Measurable (fun x => ∑ s, F s x) :=
  Finset.measurable_fun_sum _ fun s _ => hF s

private lemma stRoMeas_abs_mean (P g : X d L → ℝ) (B : ℝ)
    (hP : roProb P) (hg : ∀ σ, |g σ| ≤ B) : |roMean P g| ≤ B := by
  obtain ⟨hpos, hsum⟩ := hP
  unfold roMean
  calc |∑ σ, P σ * g σ| ≤ ∑ σ, |P σ * g σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, P σ * B := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, abs_of_pos (hpos σ)]
        exact mul_le_mul_of_nonneg_left (hg σ) (hpos σ).le
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma stRoMeas_value_eq (Z : Finset (Col d L)) (P f : Obs d L) (u : ℝ)
    (x : RoPair d L) :
    roValue Z P f u x = ∑ σ, P (rot Z u x.1 x.2) σ * f x.1 σ := rfl

private lemma stRoMeas_der_eq (Z : Finset (Col d L)) (P f : Obs d L) (a : X d L → W d L)
    (u : ℝ) (x : RoPair d L) :
    roDer Z P f a u x =
      ∑ σ, P (rot Z u x.1 x.2) σ * (f x.1 σ * lin (a σ) (companion Z u x.1 x.2))
        - (∑ σ, P (rot Z u x.1 x.2) σ * f x.1 σ) *
          (∑ σ, P (rot Z u x.1 x.2) σ * lin (a σ) (companion Z u x.1 x.2)) := rfl

private lemma stRoMeas_integrable (Z : Finset (Col d L)) (P f : Obs d L) (u : ℝ)
    (hP : roKernel P) (hf : Measurable (Function.uncurry f)) (hB : Bdd f) :
    Integrable (roValue Z P f u) (roLaw d L) := by
  obtain ⟨B, hB⟩ := hB
  have : IsProbabilityMeasure (μ d L) := by unfold μ; infer_instance
  have : IsFiniteMeasure (roLaw d L) := by
    unfold roLaw; infer_instance
  have hG : ∀ σ, Measurable fun x : RoPair d L => f x.1 σ := fun σ =>
    hf.comp (measurable_fst.prodMk measurable_const)
  have hQ : ∀ σ, Measurable fun x : RoPair d L => P (rot Z u x.1 x.2) σ := fun σ =>
    (hP.1 σ).comp (stRoMeas_rot Z u)
  have hmeas : Measurable (roValue Z P f u) := by
    have key : roValue Z P f u = fun x => ∑ σ, P (rot Z u x.1 x.2) σ * f x.1 σ :=
      funext fun x => stRoMeas_value_eq Z P f u x
    rw [key]
    exact stRoMeas_sum _ fun σ => (hQ σ).mul (hG σ)
  refine Integrable.of_bound hmeas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, stRoMeas_value_eq]
  exact stRoMeas_abs_mean (P (rot Z u x.1 x.2)) (f x.1) B (hP.2 _) (fun σ => hB _ σ)

public theorem StRoMeas : Parisi.StRoMeasStatement := by
  intro d L Z P f a hP hf hB u
  refine ⟨stRoMeas_integrable Z P f u hP hf hB, ?_⟩
  have hG : ∀ σ, Measurable fun x : RoPair d L => f x.1 σ := fun σ =>
    hf.comp (measurable_fst.prodMk measurable_const)
  have hQ : ∀ σ, Measurable fun x : RoPair d L => P (rot Z u x.1 x.2) σ := fun σ =>
    (hP.1 σ).comp (stRoMeas_rot Z u)
  have hV : ∀ σ, Measurable fun x : RoPair d L => lin (a σ) (companion Z u x.1 x.2) :=
    fun σ => (stRoMeas_lin (a σ)).comp (stRoMeas_companion Z u)
  have hA : Measurable fun x : RoPair d L => ∑ σ, P (rot Z u x.1 x.2) σ * f x.1 σ :=
    stRoMeas_sum _ fun σ => (hQ σ).mul (hG σ)
  have hB' : Measurable fun x : RoPair d L =>
      ∑ σ, P (rot Z u x.1 x.2) σ * lin (a σ) (companion Z u x.1 x.2) :=
    stRoMeas_sum _ fun σ => (hQ σ).mul (hV σ)
  have hC : Measurable fun x : RoPair d L =>
      ∑ σ, P (rot Z u x.1 x.2) σ * (f x.1 σ * lin (a σ) (companion Z u x.1 x.2)) :=
    stRoMeas_sum _ fun σ => (hQ σ).mul ((hG σ).mul (hV σ))
  have key : roDer Z P f a u = fun x =>
      ∑ σ, P (rot Z u x.1 x.2) σ * (f x.1 σ * lin (a σ) (companion Z u x.1 x.2))
        - (∑ σ, P (rot Z u x.1 x.2) σ * f x.1 σ) *
          (∑ σ, P (rot Z u x.1 x.2) σ * lin (a σ) (companion Z u x.1 x.2)) :=
    funext fun x => stRoMeas_der_eq Z P f a u x
  rw [key]
  exact hC.sub (hA.mul hB')

end Parisi.SingleTransfer.Proofs
