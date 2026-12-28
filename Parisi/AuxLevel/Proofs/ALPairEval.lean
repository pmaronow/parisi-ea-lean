module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open MeasureTheory

private lemma replicas_pair_real {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (G : Law X) (q : X × X) :
    (replicas G).toMeasure.real ((fun σ : ℕ → X => (σ 0, σ 1)) ⁻¹' {q}) =
      G.toMeasure.real {q.1} * G.toMeasure.real {q.2} := by
  obtain ⟨a, b⟩ := q
  let t : ℕ → Set X := fun i => if i = 0 then {a} else {b}
  have hS : (fun σ : ℕ → X => (σ 0, σ 1)) ⁻¹' {(a, b)} = Set.pi (↑({0, 1} : Finset ℕ)) t := by
    ext σ
    simp [t, Prod.ext_iff]
  have hm : ∀ i ∈ ({0, 1} : Finset ℕ), MeasurableSet (t i) := by
    intro i _
    dsimp only [t]
    split_ifs <;> exact measurableSet_singleton _
  have hR : (replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure := rfl
  have hP : Measure.infinitePi (fun _ : ℕ => G.toMeasure) (Set.pi (↑({0, 1} : Finset ℕ)) t) =
      G.toMeasure (t 0) * G.toMeasure (t 1) := by
    have h := Measure.infinitePi_pi (μ := fun _ : ℕ => G.toMeasure) (X := fun _ : ℕ => X)
      (s := ({0, 1} : Finset ℕ)) (t := t) hm
    rw [h, Finset.prod_pair (by norm_num)]
  rw [Measure.real, hR, hS, hP, ENNReal.toReal_mul]
  simp [t, Measure.real]

private lemma pair_preimage_measurable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : X × X) : MeasurableSet ((fun σ : ℕ → X => (σ 0, σ 1)) ⁻¹' {q}) := by
  have hm : Measurable (fun σ : ℕ → X => (σ 0, σ 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  exact hm (measurableSet_singleton q)

public theorem ALPairEval : Parisi.ALPairEvalStatement := by
  unfold Parisi.ALPairEvalStatement Parisi.alEval
  intro d L G f
  have hfun : (fun σ : ℕ → Parisi.ALSpin d L => f (σ 0, σ 1)) =
      fun σ => ∑ q : Parisi.ALSpin d L × Parisi.ALSpin d L,
        ((fun τ : ℕ → Parisi.ALSpin d L => (τ 0, τ 1)) ⁻¹' {q}).indicator (fun _ => f q) σ := by
    funext σ
    rw [Finset.sum_eq_single (σ 0, σ 1)]
    · rw [Set.indicator_of_mem (show σ ∈ (fun τ : ℕ → Parisi.ALSpin d L => (τ 0, τ 1)) ⁻¹'
        {(σ 0, σ 1)} from rfl)]
    · intro q _ hq
      apply Set.indicator_of_notMem
      intro h
      exact hq (Set.mem_singleton_iff.mp h).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hint : ∀ q : Parisi.ALSpin d L × Parisi.ALSpin d L,
      Integrable (((fun τ : ℕ → Parisi.ALSpin d L => (τ 0, τ 1)) ⁻¹' {q}).indicator
        (fun _ => f q)) (replicas G).toMeasure :=
    fun q => (integrable_const (f q)).indicator (pair_preimage_measurable q)
  rw [hfun]
  refine ⟨integrable_finsetSum _ (fun q _ => hint q), ?_⟩
  rw [integral_finsetSum _ (fun q _ => hint q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_indicator_const _ (pair_preimage_measurable q), smul_eq_mul,
    replicas_pair_real G q, Parisi.alPairWeight, mul_comm]

end Parisi.AuxLevel.Proofs
