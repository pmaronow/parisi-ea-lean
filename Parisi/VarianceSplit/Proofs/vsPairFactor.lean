module
public import Parisi.VarianceSplit.Statements.Fixed

namespace Parisi.VarianceSplit.Proofs

open MeasureTheory

private lemma vsLabel0_injective : Function.Injective (fun j : Fin 2 => j.val) :=
  fun _ _ h => Fin.ext h

private lemma vsLabel1_injective : Function.Injective (fun j : Fin 2 => 2 + j.val) := by
  intro a b h
  apply Fin.ext
  have h' : 2 + a.val = 2 + b.val := h
  omega

private lemma vsLabels_disjoint :
    Disjoint (Set.range (fun j : Fin 2 => j.val)) (Set.range (fun j : Fin 2 => 2 + j.val)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hi : i.val < 2 := i.isLt
  change 2 + j.val = i.val at hj
  omega

private lemma vsSample_continuous {V : Type} {n : ℕ} (e : Fin n → ℕ) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.sampleAt σ e) := by
  unfold Parisi.sampleAt
  exact continuous_pi fun i => continuous_apply (e i)

private lemma vsSample_measurable {V : Type} [Countable V] {n : ℕ} (e : Fin n → ℕ) :
    Measurable (fun σ : ℕ → Parisi.Spin V => Parisi.sampleAt σ e) :=
  (vsSample_continuous e).measurable

private lemma vsSample_integrable {V : Type} [Countable V] (G : Parisi.Law (Parisi.Spin V))
    {n : ℕ} (e : Fin n → ℕ) (g : (Fin n → Parisi.Spin V) → ℝ) (hg : Continuous g) :
    Integrable (fun σ : ℕ → Parisi.Spin V => g (Parisi.sampleAt σ e))
      (Parisi.replicas G).toMeasure :=
  (hg.comp (vsSample_continuous e)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma vsReplicaEval_eq_pi {V : Type} [Countable V]
    (hr : Parisi.Contracts.ReplicasStatement) (G : Parisi.Law (Parisi.Spin V))
    {n : ℕ} (e : Fin n → ℕ) (he : Function.Injective e)
    (F : C(Fin n → Parisi.Spin V, ℝ)) :
    Parisi.replicaEval G e F = ∫ x, F x ∂(Measure.pi fun _ : Fin n => G.toMeasure) := by
  have h := (hr.1 (Parisi.Spin V)).2 G n e he
  unfold Parisi.replicaEval
  rw [← h, ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable (vsSample_measurable e) F.continuous.stronglyMeasurable]

public theorem vsPairFactor : Parisi.vsPairFactorStatement := by
  unfold Parisi.vsPairFactorStatement
  intro hr V _ G F
  unfold Parisi.Contracts.ReplicasStatement at hr
  have hcorr := hr.2.1 (Parisi.Spin V) G 2 2 (fun j : Fin 2 => j.val) (fun j : Fin 2 => 2 + j.val)
    vsLabels_disjoint (⇑F) (⇑F)
    (vsSample_integrable G _ (⇑F) F.continuous)
    (vsSample_integrable G _ (⇑F) F.continuous)
  rw [hcorr, vsReplicaEval_eq_pi hr G _ vsLabel1_injective F,
    vsReplicaEval_eq_pi hr G _ vsLabel0_injective F, pow_two]

end Parisi.VarianceSplit.Proofs

public theorem Parisi.vsPairFactor : Parisi.vsPairFactorStatement :=
  Parisi.VarianceSplit.Proofs.vsPairFactor
