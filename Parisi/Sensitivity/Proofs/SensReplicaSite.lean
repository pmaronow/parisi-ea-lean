module
public import Parisi.Sensitivity.Statements.Row

namespace Parisi.Sensitivity.Proofs

open MeasureTheory
open Parisi

private lemma sign_abs_le_one (b : Bool) : |Parisi.sign b| ≤ 1 := by
  cases b <;> simp [Parisi.sign]

private lemma measurable_sign_coord {V : Type} (i : V) (k : ℕ) :
    Measurable (fun σ : ℕ → Spin V => Parisi.sign (σ k i)) := by
  have hb : Measurable (fun b : Bool => Parisi.sign b) := measurable_from_top
  exact hb.comp ((measurable_pi_apply i).comp (measurable_pi_apply k))

private lemma replicas_marginal {V : Type} (G : Law (Spin V)) (i : V) (k : ℕ) :
    ∫ σ, Parisi.sign (σ k i) ∂(replicas G).toMeasure =
      ∫ y, Parisi.sign (y i) ∂G.toMeasure := by
  have hcoord : Measurable (fun σ : ℕ → Spin V => σ k) := measurable_pi_apply k
  have hb : Measurable (fun b : Bool => Parisi.sign b) := measurable_from_top
  have hs : Measurable (fun y : Spin V => Parisi.sign (y i)) :=
    hb.comp (measurable_pi_apply i)
  have hm : (Measure.infinitePi (fun _ : ℕ => G.toMeasure)).map (fun σ : ℕ → Spin V => σ k) =
      G.toMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ => G.toMeasure) k
  calc ∫ σ, Parisi.sign (σ k i) ∂(replicas G).toMeasure
      = ∫ σ, Parisi.sign (σ k i) ∂(Measure.infinitePi (fun _ : ℕ => G.toMeasure)) := rfl
    _ = ∫ y, Parisi.sign (y i) ∂((Measure.infinitePi (fun _ : ℕ => G.toMeasure)).map
          (fun σ : ℕ → Spin V => σ k)) :=
        (integral_map hcoord.aemeasurable hs.aestronglyMeasurable).symm
    _ = ∫ y, Parisi.sign (y i) ∂G.toMeasure := by rw [hm]

private lemma integrable_sign_coord {V : Type} (G : Law (Spin V)) (i : V) (k : ℕ) :
    Integrable (fun σ : ℕ → Spin V => Parisi.sign (σ k i)) (replicas G).toMeasure :=
  (integrable_const (1 : ℝ)).mono' (measurable_sign_coord i k).aestronglyMeasurable
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact sign_abs_le_one _)

private lemma integrable_u_site {V : Type} (G : Law (Spin V)) (i : V) :
    Integrable (fun σ : ℕ → Spin V => Parisi.u σ 0 1 i) (replicas G).toMeasure := by
  have hmeas : Measurable (fun σ : ℕ → Spin V => Parisi.u σ 0 1 i) :=
    (measurable_sign_coord i 0).mul (measurable_sign_coord i 1)
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs]
  show |Parisi.sign (σ 0 i) * Parisi.sign (σ 1 i)| ≤ 1
  rw [abs_mul]
  exact (mul_le_mul (sign_abs_le_one _) (sign_abs_le_one _) (abs_nonneg _) zero_le_one).trans
    (by norm_num)

public theorem SensReplicaSite : Parisi.SensReplicaSiteStatement := by
  unfold Parisi.SensReplicaSiteStatement
  intro hR V _ G i
  unfold Parisi.Contracts.ReplicasStatement at hR
  have hdisj : Disjoint (Set.range (fun _ : Fin 1 => (0 : ℕ)))
      (Set.range (fun _ : Fin 1 => (1 : ℕ))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simp at hb
  have key := hR.2.1 (Spin V) G 1 1 (fun _ => 0) (fun _ => 1) hdisj
    (fun x : Fin 1 → Spin V => Parisi.sign (x 0 i))
    (fun x : Fin 1 → Spin V => Parisi.sign (x 0 i))
    (integrable_sign_coord G i 0) (integrable_sign_coord G i 1)
  have h1 : Parisi.replicaEval G (fun _ : Fin 1 => (0 : ℕ))
      (fun x : Fin 1 → Spin V => Parisi.sign (x 0 i)) =
      ∫ y, Parisi.sign (y i) ∂G.toMeasure :=
    replicas_marginal G i 0
  have h2 : Parisi.replicaEval G (fun _ : Fin 1 => (1 : ℕ))
      (fun x : Fin 1 → Spin V => Parisi.sign (x 0 i)) =
      ∫ y, Parisi.sign (y i) ∂G.toMeasure :=
    replicas_marginal G i 1
  have hsq : Parisi.sensLawSq (Sum.inl i) G = (∫ y, Parisi.sign (y i) ∂G.toMeasure) ^ 2 := rfl
  refine ⟨integrable_u_site G i, ?_⟩
  calc ∫ σ, Parisi.u σ 0 1 i ∂(replicas G).toMeasure
      = ∫ σ, Parisi.sign (σ 0 i) * Parisi.sign (σ 1 i) ∂(replicas G).toMeasure := rfl
    _ = Parisi.replicaEval G (fun _ : Fin 1 => (0 : ℕ))
          (fun x : Fin 1 → Spin V => Parisi.sign (x 0 i)) *
        Parisi.replicaEval G (fun _ : Fin 1 => (1 : ℕ))
          (fun x : Fin 1 → Spin V => Parisi.sign (x 0 i)) := key
    _ = (∫ y, Parisi.sign (y i) ∂G.toMeasure) * (∫ y, Parisi.sign (y i) ∂G.toMeasure) := by
        rw [h1, h2]
    _ = Parisi.sensLawSq (Sum.inl i) G := by
        rw [hsq, sq]

public theorem _root_.Parisi.SensReplicaSite : Parisi.SensReplicaSiteStatement :=
  Parisi.Sensitivity.Proofs.SensReplicaSite

end Parisi.Sensitivity.Proofs
