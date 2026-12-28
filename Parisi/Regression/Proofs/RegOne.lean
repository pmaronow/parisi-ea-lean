module
public import Parisi.Regression.Statements.Transfer
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Parisi.Regression.Proofs

open MeasureTheory

private lemma replicas_toMeasure_eq {V : Type} (G : Parisi.Law (Parisi.Spin V)) :
    (Parisi.replicas G).toMeasure =
      Measure.infinitePi fun _ : ℕ => G.toMeasure :=
  rfl

private lemma replicas_map_eval {V : Type} (G : Parisi.Law (Parisi.Spin V)) (a : ℕ) :
    (Measure.infinitePi fun _ : ℕ => G.toMeasure).map
        (fun τ : ℕ → Parisi.Spin V => τ a) = G.toMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ => G.toMeasure) a

private lemma replicas_integrable {V : Type} [Fintype V] (G : Parisi.Law (Parisi.Spin V))
    (a : ℕ) (f : Parisi.Spin V → ℝ) :
    Integrable (fun τ : ℕ → Parisi.Spin V => f (τ a))
      (Parisi.replicas G).toMeasure := by
  rw [replicas_toMeasure_eq]
  have hev : Measurable (fun τ : ℕ → Parisi.Spin V => τ a) := measurable_pi_apply a
  have h1 : Integrable f
      ((Measure.infinitePi fun _ : ℕ => G.toMeasure).map
        (fun τ : ℕ → Parisi.Spin V => τ a)) := by
    rw [replicas_map_eval]
    exact Integrable.of_finite
  exact (integrable_map_measure h1.aestronglyMeasurable hev.aemeasurable).1 h1

private lemma replicas_integral {V : Type} [Fintype V] [DecidableEq V]
    (G : Parisi.Law (Parisi.Spin V)) (a : ℕ) (f : Parisi.Spin V → ℝ) :
    (∫ τ, f (τ a) ∂(Parisi.replicas G).toMeasure) =
      ∑ σ, G.toMeasure.real {σ} * f σ := by
  have hev : Measurable (fun τ : ℕ → Parisi.Spin V => τ a) := measurable_pi_apply a
  have hfin : Integrable f G.toMeasure := Integrable.of_finite
  have hmap := replicas_map_eval G a
  have hcm : AEStronglyMeasurable f
      ((Measure.infinitePi fun _ : ℕ => G.toMeasure).map
        (fun τ : ℕ → Parisi.Spin V => τ a)) := by
    rw [hmap]
    exact hfin.aestronglyMeasurable
  have hpush : (∫ y, f y ∂G.toMeasure) =
      ∫ τ, f (τ a) ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure) := by
    have h := integral_map (μ := Measure.infinitePi fun _ : ℕ => G.toMeasure)
      (φ := fun τ : ℕ → Parisi.Spin V => τ a) hev.aemeasurable hcm
    rw [hmap] at h
    exact h
  rw [replicas_toMeasure_eq, ← hpush, integral_fintype hfin]
  simp [smul_eq_mul]

public theorem RegOne : Parisi.RegOneStatement := by
  unfold Parisi.RegOneStatement Parisi.regOne
  intro V _ _ G a f
  exact ⟨replicas_integrable G a f, replicas_integral G a f⟩

end Parisi.Regression.Proofs
