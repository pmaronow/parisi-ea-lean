module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory

private theorem xsFresh_first_sample {d : Dim} {L : Side} {n : ℕ}
    (U : Parisi.Spatial.Test d L) (hU : Parisi.Spatial.First n U)
    (σ : Parisi.Spatial.Config d L) :
    U (Parisi.xsExtend (Parisi.sampleAt σ (fun i : Fin n => (i : ℕ)))) = U σ := by
  apply hU
  intro i hi
  simp [Parisi.xsExtend, Parisi.sampleAt, hi]

private theorem xsFresh_map_eval {X : Type} [MeasurableSpace X] (G : Law X) (n : ℕ) :
    (Parisi.replicas G).toMeasure.map (fun σ : ℕ → X => σ n) = G.toMeasure := by
  have h : (Parisi.replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure :=
    rfl
  rw [h]
  exact Measure.infinitePi_map_eval _ n

private theorem xsFresh_integrable_feature {d : Dim} {L : Side} (G : Law (Parisi.XsSpin d L))
    (j : Parisi.XsJ d L) (n : ℕ) :
    Integrable (fun σ : Parisi.Spatial.Config d L => Parisi.feature (σ n) j)
      (Parisi.replicas G).toMeasure := by
  have hmeas : Measurable (fun c : Parisi.XsSpin d L => Parisi.feature c j) :=
    measurable_of_countable _
  have hev : Measurable (fun σ : Parisi.Spatial.Config d L => σ n) :=
    measurable_pi_apply n
  have hg : Integrable (fun c : Parisi.XsSpin d L => Parisi.feature c j) G.toMeasure :=
    Integrable.of_finite
  rw [← xsFresh_map_eval G n] at hg
  exact (integrable_map_measure hmeas.aestronglyMeasurable hev.aemeasurable).mp hg

private theorem xsFresh_mean_feature {d : Dim} {L : Side} (G : Law (Parisi.XsSpin d L))
    (j : Parisi.XsJ d L) (n : ℕ) :
    ∫ σ : Parisi.Spatial.Config d L, Parisi.feature (σ n) j ∂(Parisi.replicas G).toMeasure =
      Parisi.xsMag G j := by
  have hmeas : Measurable (fun c : Parisi.XsSpin d L => Parisi.feature c j) :=
    measurable_of_countable _
  have hev : Measurable (fun σ : Parisi.Spatial.Config d L => σ n) :=
    measurable_pi_apply n
  unfold Parisi.xsMag
  rw [← xsFresh_map_eval G n, integral_map hev.aemeasurable hmeas.aestronglyMeasurable]

public theorem XsFresh : Parisi.XsFreshStatement := by
  intro hR d L G j n U hF hU
  have hdisj : Disjoint (Set.range (fun i : Fin n => (i : ℕ)))
      (Set.range (fun _ : Fin 1 => n)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx1 hx2
    obtain ⟨i, rfl⟩ := hx1
    obtain ⟨k, hk⟩ := hx2
    have h1 := i.isLt
    simp only at hk
    omega
  have hint1 : Integrable
      (fun σ : Parisi.Spatial.Config d L =>
        U (Parisi.xsExtend (Parisi.sampleAt σ (fun i : Fin n => (i : ℕ)))))
      (Parisi.replicas G).toMeasure := by
    have hfun : (fun σ : Parisi.Spatial.Config d L =>
        U (Parisi.xsExtend (Parisi.sampleAt σ (fun i : Fin n => (i : ℕ))))) = U :=
      funext fun σ => xsFresh_first_sample U hF σ
    rw [hfun]
    exact hU.2.2 G
  have hint2 : Integrable
      (fun σ : Parisi.Spatial.Config d L =>
        (fun c : Fin 1 → Parisi.XsSpin d L => Parisi.feature (c 0) j)
          (Parisi.sampleAt σ (fun _ : Fin 1 => n)))
      (Parisi.replicas G).toMeasure :=
    xsFresh_integrable_feature G j n
  have key := hR.2.1 (Parisi.XsSpin d L) G n 1 (fun i : Fin n => (i : ℕ))
    (fun _ : Fin 1 => n) hdisj
    (fun c : Fin n → Parisi.XsSpin d L => U (Parisi.xsExtend c))
    (fun c : Fin 1 → Parisi.XsSpin d L => Parisi.feature (c 0) j) hint1 hint2
  have hpt : ∀ σ : Parisi.Spatial.Config d L,
      U σ * Parisi.feature (σ n) j =
        (fun c : Fin n → Parisi.XsSpin d L => U (Parisi.xsExtend c))
            (Parisi.sampleAt σ (fun i : Fin n => (i : ℕ))) *
          (fun c : Fin 1 → Parisi.XsSpin d L => Parisi.feature (c 0) j)
            (Parisi.sampleAt σ (fun _ : Fin 1 => n)) := by
    intro σ
    dsimp only
    rw [xsFresh_first_sample U hF σ]
    rfl
  have hrhs1 : Parisi.replicaEval G (fun i : Fin n => (i : ℕ))
      (fun c : Fin n → Parisi.XsSpin d L => U (Parisi.xsExtend c)) = Parisi.xsMean G U := by
    unfold Parisi.replicaEval Parisi.xsMean
    congr 1
    funext σ
    exact xsFresh_first_sample U hF σ
  have hrhs2 : Parisi.replicaEval G (fun _ : Fin 1 => n)
      (fun c : Fin 1 → Parisi.XsSpin d L => Parisi.feature (c 0) j) = Parisi.xsMag G j := by
    unfold Parisi.replicaEval
    exact xsFresh_mean_feature G j n
  unfold Parisi.xsMean
  calc ∫ σ, U σ * Parisi.feature (σ n) j ∂(Parisi.replicas G).toMeasure
      = ∫ σ, (fun c : Fin n → Parisi.XsSpin d L => U (Parisi.xsExtend c))
            (Parisi.sampleAt σ (fun i : Fin n => (i : ℕ))) *
          (fun c : Fin 1 → Parisi.XsSpin d L => Parisi.feature (c 0) j)
            (Parisi.sampleAt σ (fun _ : Fin 1 => n)) ∂(Parisi.replicas G).toMeasure :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = Parisi.replicaEval G (fun i : Fin n => (i : ℕ))
            (fun c : Fin n → Parisi.XsSpin d L => U (Parisi.xsExtend c)) *
          Parisi.replicaEval G (fun _ : Fin 1 => n)
            (fun c : Fin 1 → Parisi.XsSpin d L => Parisi.feature (c 0) j) := key
    _ = (∫ σ, U σ ∂(Parisi.replicas G).toMeasure) * Parisi.xsMag G j := by
        rw [hrhs1, hrhs2]
        rfl

end Parisi.ExchangeScore.Proofs
