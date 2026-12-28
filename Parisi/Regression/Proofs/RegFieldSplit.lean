module
public import Parisi.Regression.Statements.Comparison

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.Regression.Proofs
open Parisi Local Contracts

private theorem rfs_elim_split {I J : Type} (x : I ⊕ J → ℝ) :
    Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) = x := by
  funext e
  cases e <;> rfl

private theorem rfs_mean_eq {V : Type} [Fintype V] [DecidableEq V] (a : Noise V)
    (T : RegSample V → ℂ) (M : ℝ) (hT : Measurable T) (hTM : ∀ x, ‖T x‖ ≤ M)
    (hG : regSampling (iid (Features V)).toMeasure (regG a)) :
    regSpinMean a T = ∫ x, regTestAt T (regG a x) ∂(iid (Features V)).toMeasure := by
  obtain ⟨-, -, -, hprob, -, hint⟩ := hG
  have hf : StronglyMeasurable (fun y : (Features V → ℝ) × RegSample V => T y.2) :=
    (hT.comp measurable_snd).stronglyMeasurable
  have hI : Integrable (fun y : (Features V → ℝ) × RegSample V => T y.2)
      (regJoint (iid (Features V)).toMeasure (regG a)) :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun y => hTM y.2)
  obtain ⟨-, hfub⟩ := hint ℂ (fun y : (Features V → ℝ) × RegSample V => T y.2) hf
  calc regSpinMean a T
      = ∫ y, T y.2 ∂(regJoint (iid (Features V)).toMeasure (regG a)) := rfl
    _ = ∫ x, ∫ τ, T (x, τ).2 ∂(replicas (regG a x)).toMeasure ∂(iid (Features V)).toMeasure :=
        hfub hI
    _ = ∫ x, regTestAt T (regG a x) ∂(iid (Features V)).toMeasure := rfl

private theorem rfs_split_integral {I J : Type} (Ψ : (I → ℝ) × (J → ℝ) → ℂ) (M : ℝ)
    (hΨm : Measurable Ψ) (hΨM : ∀ q, ‖Ψ q‖ ≤ M) (hsplit : regSplit I J) :
    ∫ x, Ψ (fun i => x (Sum.inl i), fun j => x (Sum.inr j)) ∂(iid (I ⊕ J)).toMeasure =
      ∫ z, ∫ d, Ψ (z, d) ∂(iid J).toMeasure ∂(iid I).toMeasure := by
  unfold regSplit at hsplit
  have hI : Integrable Ψ ((iid I).toMeasure.prod (iid J).toMeasure) :=
    Integrable.of_bound hΨm.aestronglyMeasurable M (ae_of_all _ hΨM)
  calc ∫ x, Ψ (fun i => x (Sum.inl i), fun j => x (Sum.inr j)) ∂(iid (I ⊕ J)).toMeasure
      = ∫ q, Ψ q ∂(Measure.map (fun x : I ⊕ J → ℝ =>
          (fun i => x (Sum.inl i), fun j => x (Sum.inr j))) (iid (I ⊕ J)).toMeasure) :=
        (integral_map hsplit.measurable.aemeasurable hΨm.aestronglyMeasurable).symm
    _ = ∫ q, Ψ q ∂((iid I).toMeasure.prod (iid J).toMeasure) := by
        rw [hsplit.map_eq]
    _ = ∫ z, ∫ d, Ψ (z, d) ∂(iid J).toMeasure ∂(iid I).toMeasure := integral_prod Ψ hI

private theorem rfs_energy {C : Radius} (p : Parameters) (s : RegSite C) (v : s.U → ℝ)
    (z : s.U → ℝ) (d : Edge s.U → ℝ) :
    regG (regWith p s v) (Sum.elim z d) =
      regPhysical p s (d, fun j => Real.sqrt (v j) * z j, 0) := by
  unfold regG regPhysical
  congr 1
  funext σ
  simp [amplitudeEnergy, regWith, Fintype.sum_sum_type, feature]

public theorem RegFieldSplit : Parisi.RegFieldSplitStatement := by
  unfold Parisi.RegFieldSplitStatement
  intro p C s v T M hT hTM _hmeas hsplit hsamp
  unfold Parisi.regBounded at hT hTM
  obtain ⟨hTm, -, hTb⟩ := hT
  obtain ⟨hAm, -, hAb⟩ := hTM
  have hmean := rfs_mean_eq (regWith p s v) T M hTm hTb hsamp
  have hΨm : Measurable (fun q : (s.U → ℝ) × (Edge s.U → ℝ) =>
      regTestAt T (regG (regWith p s v) (Sum.elim q.1 q.2))) := by
    have hSE : Measurable (fun q : (s.U → ℝ) × (Edge s.U → ℝ) =>
        (Sum.elim q.1 q.2 : Features s.U → ℝ)) := by
      refine Measurable.of_eval fun e => ?_
      rcases e with i | j
      · exact (measurable_pi_apply i).comp measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    obtain ⟨hGm, -⟩ := hsamp
    exact hAm.comp (hGm.comp hSE)
  have hΨM : ∀ q : (s.U → ℝ) × (Edge s.U → ℝ),
      ‖regTestAt T (regG (regWith p s v) (Sum.elim q.1 q.2))‖ ≤ M := fun q => hAb _
  have hfub := rfs_split_integral
    (fun q : (s.U → ℝ) × (Edge s.U → ℝ) => regTestAt T (regG (regWith p s v) (Sum.elim q.1 q.2)))
    M hΨm hΨM hsplit
  have hreal : ∫ x, regTestAt T (regG (regWith p s v) x) ∂(iid (Features s.U)).toMeasure =
      ∫ x, regTestAt T (regG (regWith p s v)
        (Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j))))
        ∂(iid (Features s.U)).toMeasure := by
    congr 1
    funext x
    rw [rfs_elim_split x]
  rw [hmean, hreal]
  refine hfub.trans ?_
  unfold Parisi.regScaled Parisi.regFieldTest
  congr 1
  funext z
  dsimp only
  congr 1
  funext d
  rw [rfs_energy]

end Parisi.Regression.Proofs
