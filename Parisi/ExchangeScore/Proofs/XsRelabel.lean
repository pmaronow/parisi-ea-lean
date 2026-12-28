module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory

private lemma replicas_map_perm {X : Type} [MeasurableSpace X] (G : Parisi.Law X)
    (e : Equiv.Perm ℕ) :
    (Parisi.replicas G).toMeasure.map (fun σ : ℕ → X => σ ∘ e) =
      (Parisi.replicas G).toMeasure := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => X)
    (fun _ : ℕ => G.toMeasure) e.symm
  have hf : (fun σ : ℕ → X => σ ∘ e) = Equiv.piCongrLeft (fun _ : ℕ => X) e.symm := by
    funext σ b
    simp [Equiv.piCongrLeft_apply]
  show (Measure.infinitePi fun _ : ℕ => G.toMeasure).map (fun σ : ℕ → X => σ ∘ e) =
    Measure.infinitePi fun _ : ℕ => G.toMeasure
  rw [hf]
  exact h

private lemma perm_measurable {X : Type} [MeasurableSpace X] (e : Equiv.Perm ℕ) :
    Measurable (fun σ : ℕ → X => σ ∘ e) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))

private lemma integral_replicas_perm {X : Type} [MeasurableSpace X] (G : Parisi.Law X)
    (e : Equiv.Perm ℕ) (F : (ℕ → X) → ℝ) (hF : Measurable F) :
    ∫ σ, F (σ ∘ e) ∂(Parisi.replicas G).toMeasure =
      ∫ σ, F σ ∂(Parisi.replicas G).toMeasure := by
  have key : ∫ σ, F σ ∂((Parisi.replicas G).toMeasure.map (fun σ : ℕ → X => σ ∘ e)) =
      ∫ σ, F (σ ∘ e) ∂(Parisi.replicas G).toMeasure :=
    integral_map (perm_measurable e).aemeasurable hF.aestronglyMeasurable
  rw [replicas_map_perm] at key
  exact key.symm

private lemma integrable_replicas_perm {X : Type} [MeasurableSpace X] (G : Parisi.Law X)
    (e : Equiv.Perm ℕ) (F : (ℕ → X) → ℝ) (hF : Measurable F)
    (hI : Integrable F (Parisi.replicas G).toMeasure) :
    Integrable (fun σ => F (σ ∘ e)) (Parisi.replicas G).toMeasure := by
  have key : Integrable F ((Parisi.replicas G).toMeasure.map (fun σ : ℕ → X => σ ∘ e)) := by
    rw [replicas_map_perm]
    exact hI
  exact (integrable_map_measure hF.aestronglyMeasurable (perm_measurable e).aemeasurable).1 key

public theorem XsRelabel : Parisi.XsRelabelStatement := by
  unfold Parisi.XsRelabelStatement
  intro d L G n F H hFn hHn hsymm
  unfold Parisi.xsNice at hFn hHn
  unfold Parisi.xsSymm Parisi.xsLast at hsymm
  obtain ⟨hFm, -, hFint⟩ := hFn
  obtain ⟨hHm, -, hHint⟩ := hHn
  have hFi : Integrable F (Parisi.replicas G).toMeasure := hFint G
  have hHi : Integrable H (Parisi.replicas G).toMeasure := hHint G
  have hFs := integral_replicas_perm G (Equiv.swap n (n+1)) F hFm
  have hHs := integral_replicas_perm G (Equiv.swap n (n+1)) H hHm
  have hFsI := integrable_replicas_perm G (Equiv.swap n (n+1)) F hFm hFi
  have hHsI := integrable_replicas_perm G (Equiv.swap n (n+1)) H hHm hHi
  have h1 : ∫ σ, (F σ + F (σ ∘ Equiv.swap n (n+1))) ∂(Parisi.replicas G).toMeasure =
      ∫ σ, 2 * (H σ + H (σ ∘ Equiv.swap n (n+1))) ∂(Parisi.replicas G).toMeasure := by
    congr 1
    funext σ
    exact hsymm σ
  rw [integral_add hFi hFsI, integral_const_mul, integral_add hHi hHsI, hFs, hHs] at h1
  unfold Parisi.xsMean
  linarith

end Parisi.ExchangeScore.Proofs
