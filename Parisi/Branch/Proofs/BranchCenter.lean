module
public import Parisi.Branch.Statements.Site

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Branch Parisi.Local

private lemma pad_apply_fin {V : Type} {n : ℕ} (u : Fin n → Spin V) (i : Fin n) :
    pad u i.val = u i := by
  simp [pad]

private lemma weighted_pad_fin {V : Type} [Fintype V] {n : ℕ} (w : V → ℝ)
    (σ : ℕ → Spin V) (i j : Fin n) :
    weighted w σ i.val j.val = weighted w (pad (fun t : Fin n => σ t.val)) i.val j.val := by
  unfold weighted
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Parisi.u, pad_apply_fin]

private lemma measurable_weighted_readOff {V : Type} [Fintype V] {n : ℕ} (F : Test n)
    (w : V → ℝ) :
    Measurable (fun σ : ℕ → Spin V => readOff F (weighted w σ)) := by
  have hG : Measurable (fun u : Fin n → Spin V => readOff F (weighted w (pad u))) :=
    measurable_of_finite _
  have hR : Measurable (fun σ : ℕ → Spin V => fun t : Fin n => σ t.val) :=
    Measurable.of_eval (fun t : Fin n => measurable_pi_apply (t.val : ℕ))
  have heq : (fun σ : ℕ → Spin V => readOff F (weighted w σ)) =
      fun σ => readOff F (weighted w (pad (fun t : Fin n => σ t.val))) := by
    funext σ
    unfold readOff
    congr 1
    funext k
    exact weighted_pad_fin w σ k.val.1 k.val.2
  rw [heq]
  exact hG.comp hR

private lemma measurable_repIntegral {X : Type} [MeasurableSpace X]
    (hrep : Measurable (replicas (X := X))) (f : (ℕ → X) → ℝ) (hf : Measurable f) :
    StronglyMeasurable (fun G : Law X => ∫ σ, f σ ∂(replicas G).toMeasure) := by
  let κ : Kernel (Law X) (ℕ → X) :=
    ⟨fun G => (replicas G).toMeasure, measurable_subtype_coe.comp hrep⟩
  have : IsMarkovKernel κ := ⟨fun G => (inferInstance : IsProbabilityMeasure (replicas G).toMeasure)⟩
  exact StronglyMeasurable.integral_kernel (κ := κ) hf.stronglyMeasurable

public theorem BranchCenter : Parisi.BranchCenterStatement := by
  unfold Parisi.BranchCenterStatement
  intro hr _hk n x hx
  have hr1 : Measurable (replicas (X := Spin x.D.V)) := by
    have h := hr
    unfold Parisi.Contracts.ReplicasStatement at h
    exact (h.1 (Spin x.D.V)).1
  have hbd : ∀ σ, ‖x.fullTest σ‖ ≤ x.d.A := fun σ => by
    rw [Real.norm_eq_abs]
    exact hx σ
  have hfm : Measurable x.fullTest := measurable_weighted_readOff x.d.F (x.D.K x.i)
  have hmean : ∀ G : Law (Spin x.D.V),
      ‖∫ σ, x.fullTest σ ∂(replicas G).toMeasure‖ ≤ x.d.A := by
    intro G
    have h := norm_integral_le_of_norm_le_const (μ := (replicas G).toMeasure) (ae_of_all _ hbd)
    rwa [probReal_univ, mul_one] at h
  have hsm := measurable_repIntegral hr1 x.fullTest hfm
  refine ⟨fun G => Integrable.of_bound hfm.aestronglyMeasurable x.d.A (ae_of_all _ hbd),
    Integrable.of_bound hsm.aestronglyMeasurable x.d.A (ae_of_all _ hmean), ?_⟩
  have h3 := norm_integral_le_of_norm_le_const
    (μ := (profileEnsemble x.d.p x.D.K).toMeasure) (ae_of_all _ hmean)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h3
  exact h3

end Parisi.Branch.Proofs
