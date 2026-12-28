module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private def sgnPair {V : Type} (x y : V) (s : Fin 1 → Spin V) : ℝ :=
  sign (s 0 x) * sign (s 0 y)

private lemma measurable_sign_eval {V : Type} (x : V) :
    Measurable (fun s : Spin V => sign (s x)) :=
  (measurable_of_countable (sign : Bool → ℝ)).comp (measurable_pi_apply x)

private lemma measurable_sign_mul_eval {V : Type} (x y : V) :
    Measurable (fun s : Spin V => sign (s x) * sign (s y)) :=
  (measurable_sign_eval x).mul (measurable_sign_eval y)

private lemma measurable_sgnPair {V : Type} (x y : V) :
    Measurable (sgnPair x y) :=
  (measurable_sign_mul_eval x y).comp (measurable_pi_apply (0 : Fin 1))

private lemma abs_sign_mul_le (a b : Bool) : |sign a * sign b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [sign]

private lemma abs_sgnPair_le {V : Type} (x y : V) (s : Fin 1 → Spin V) :
    |sgnPair x y s| ≤ 1 :=
  abs_sign_mul_le _ _

private lemma abs_mul_le_one_of {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

private lemma measurable_sampleAt {X : Type} [MeasurableSpace X] {n : ℕ} (e : Fin n → ℕ) :
    Measurable (fun σ : ℕ → X => sampleAt σ e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

private lemma integrable_sgnPair {V : Type} (x y : V) (G : Law (Spin V)) (c : ℕ) :
    Integrable (fun σ : ℕ → Spin V => sgnPair x y (sampleAt σ (fun _ : Fin 1 => c)))
      (replicas G).toMeasure :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_sgnPair x y).comp (measurable_sampleAt _)).aestronglyMeasurable
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact abs_sgnPair_le x y _)

private lemma replicaEval_sgnPair {V : Type} (hR : Contracts.ReplicasStatement)
    (x y : V) (G : Law (Spin V)) (c : ℕ) :
    replicaEval G (fun _ : Fin 1 => c) (sgnPair x y) = AuxPath.pairMean x y G := by
  have hinj : Function.Injective (fun _ : Fin 1 => c) := fun a b _ => Subsingleton.elim a b
  have hmap : Measure.map (fun σ : ℕ → Spin V => sampleAt σ (fun _ : Fin 1 => c))
      (replicas G).toMeasure = Measure.pi (fun _ : Fin 1 => G.toMeasure) :=
    (hR.1 (Spin V)).2 G 1 (fun _ : Fin 1 => c) hinj
  have hmp := measurePreserving_eval (μ := fun _ : Fin 1 => G.toMeasure) (0 : Fin 1)
  have hg : Measurable (fun t : Spin V => sign (t x) * sign (t y)) :=
    measurable_sign_mul_eval x y
  unfold replicaEval
  calc ∫ σ, sgnPair x y (sampleAt σ (fun _ : Fin 1 => c)) ∂(replicas G).toMeasure
      = ∫ s, sgnPair x y s ∂(Measure.map (fun σ : ℕ → Spin V => sampleAt σ (fun _ : Fin 1 => c))
          (replicas G).toMeasure) :=
        (integral_map (measurable_sampleAt _).aemeasurable
          (measurable_sgnPair x y).aestronglyMeasurable).symm
    _ = ∫ s, sgnPair x y s ∂(Measure.pi (fun _ : Fin 1 => G.toMeasure)) := by rw [hmap]
    _ = ∫ t, sign (t x) * sign (t y) ∂((Measure.pi (fun _ : Fin 1 => G.toMeasure)).map
          (Function.eval (0 : Fin 1))) :=
        (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ t, sign (t x) * sign (t y) ∂G.toMeasure := by rw [hmp.map_eq]
    _ = AuxPath.pairMean x y G := rfl

public theorem auxPathRespReplica : Parisi.auxPathRespReplicaStatement := by
  unfold Parisi.auxPathRespReplicaStatement
  intro hR V _ _ x y G _hint
  have hdisj : Disjoint (Set.range (fun _ : Fin 1 => (0 : ℕ)))
      (Set.range (fun _ : Fin 1 => (1 : ℕ))) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    norm_num at hb
  have hI0 := integrable_sgnPair x y G 0
  have hI1 := integrable_sgnPair x y G 1
  have hsplit := (hR.2.1 (Spin V) G 1 1 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) hdisj
    (sgnPair x y) (sgnPair x y) hI0 hI1)
  have hpoint : (fun σ : ℕ → Spin V => u σ 0 1 x * u σ 0 1 y) =
      fun σ => sgnPair x y (sampleAt σ (fun _ : Fin 1 => 0)) *
        sgnPair x y (sampleAt σ (fun _ : Fin 1 => 1)) := by
    funext σ
    simp only [u, sgnPair, sampleAt]
    ring
  have hprod : Integrable (fun σ : ℕ → Spin V =>
      sgnPair x y (sampleAt σ (fun _ : Fin 1 => 0)) *
        sgnPair x y (sampleAt σ (fun _ : Fin 1 => 1)))
      (replicas G).toMeasure :=
    (integrable_const (1 : ℝ)).mono'
      ((((measurable_sgnPair x y).comp (measurable_sampleAt _)).mul
        ((measurable_sgnPair x y).comp (measurable_sampleAt _))).aestronglyMeasurable)
      (ae_of_all _ fun σ => by
        rw [Real.norm_eq_abs]
        exact abs_mul_le_one_of (abs_sgnPair_le x y _) (abs_sgnPair_le x y _))
  rw [hpoint]
  refine ⟨hprod, ?_⟩
  rw [hsplit, replicaEval_sgnPair hR x y G 0, replicaEval_sgnPair hR x y G 1, sq]

end Parisi.AuxPath.Proofs
