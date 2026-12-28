module
public import Parisi.AuxPath.Statements.IPMark

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
namespace Parisi.AuxPath.Proofs

private lemma integral_eval_zero_infinitePi {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (G : X → ℝ) (hG : Measurable G) :
    ∫ y : ℕ → X, G (y 0) ∂(Measure.infinitePi (fun _ : ℕ => μ)) = ∫ b, G b ∂μ := by
  calc ∫ y : ℕ → X, G (y 0) ∂(Measure.infinitePi (fun _ : ℕ => μ))
      = ∫ b, G b ∂((Measure.infinitePi (fun _ : ℕ => μ)).map (fun y : ℕ → X => y 0)) :=
        (integral_map (measurable_pi_apply 0).aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ b, G b ∂μ := by rw [Measure.infinitePi_map_eval]

private lemma integrable_of_abs_le_one {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (F : X → ℝ) (hF : Measurable F) (h : ∀ x, |F x| ≤ 1) :
    Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

public theorem auxPathIPProject : Parisi.auxPathIPProjectStatement := by
  intro Ω A Δ B _ _ _ _ P Q _ _ k l _ _ hk hl f hf hmap g hg hb

  have hJ : ∀ i : ℕ, Measurable (fun z : Ω × (ℕ → A) => f z.1 (z.2 i)) := by
    intro i
    have h1 : Measurable (fun z : Ω × (ℕ → A) => (z.1, z.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hf.comp h1
  have hT : Measurable (fun z : Ω × (ℕ → A) => fun i : ℕ => f z.1 (z.2 i)) := by
    apply Measurable.of_eval
    intro i
    exact hJ i
  have hG0 : Measurable (fun z : Ω × (ℕ → A) => g (f z.1 (z.2 0))) := hg.comp (hJ 0)
  have hI0 : Integrable (fun z : Ω × (ℕ → A) => g (f z.1 (z.2 0)))
      (P ⊗ₘ probabilityReplicaKernel k hk) :=
    integrable_of_abs_le_one _ _ hG0 (fun z => hb _)
  have hgl : Measurable (fun y : ℕ → B => g (y 0)) := hg.comp (measurable_pi_apply 0)
  have hgq : Measurable (fun z : Δ × (ℕ → B) => g (z.2 0)) := hgl.comp measurable_snd
  have hI1 : Integrable (fun z : Δ × (ℕ → B) => g (z.2 0))
      (Q ⊗ₘ probabilityReplicaKernel l hl) :=
    integrable_of_abs_le_one _ _ hgq (fun z => hb _)
  have hgp : ∀ p : Ω, Measurable (fun a => g (f p a)) := by
    intro p
    have h1 : Measurable (fun a : A => (p, a)) := measurable_const.prodMk measurable_id
    exact hg.comp (hf.comp h1)

  have hL : (∫ p, (∫ a, g (f p a) ∂k p) ∂P) =
      ∫ z, g (f z.1 (z.2 0)) ∂(P ⊗ₘ probabilityReplicaKernel k hk) := by
    rw [Measure.integral_compProd hI0]
    congr 1
    funext p
    exact (integral_eval_zero_infinitePi (k p) (fun a => g (f p a)) (hgp p)).symm

  calc (∫ p, (∫ a, g (f p a) ∂k p) ∂P)
      = ∫ z, g (f z.1 (z.2 0)) ∂(P ⊗ₘ probabilityReplicaKernel k hk) := hL
    _ = ∫ y : ℕ → B, g (y 0)
          ∂((P ⊗ₘ probabilityReplicaKernel k hk).map (fun p i => f p.1 (p.2 i))) := by
        rw [integral_map hT.aemeasurable hgl.aestronglyMeasurable]
    _ = ∫ y : ℕ → B, g (y 0) ∂(probabilityReplicaKernel l hl ∘ₘ Q) := by rw [hmap]
    _ = ∫ y : ℕ → B, g (y 0) ∂((Q ⊗ₘ probabilityReplicaKernel l hl).snd) := by
        rw [Measure.snd_compProd]
    _ = ∫ z : Δ × (ℕ → B), g (z.2 0) ∂(Q ⊗ₘ probabilityReplicaKernel l hl) :=
        integral_map measurable_snd.aemeasurable hgl.aestronglyMeasurable
    _ = ∫ q : Δ, (∫ y : ℕ → B, g (y 0) ∂(probabilityReplicaKernel l hl q)) ∂Q :=
        Measure.integral_compProd hI1
    _ = ∫ q : Δ, (∫ b, g b ∂(l q)) ∂Q := by
        congr 1
        funext q
        exact integral_eval_zero_infinitePi (l q) g hg

end Parisi.AuxPath.Proofs
