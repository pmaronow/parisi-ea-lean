module
public import Parisi.PinSeries.Statements.Expansion

namespace Parisi.PinSeries.Proofs

open MeasureTheory Set
open scoped Classical

private lemma measurableSet_pinEvent {V : Type} (B : Finset V) :
    MeasurableSet (Parisi.pinEvent B) := by
  have h : Parisi.pinEvent B = ⋂ x ∈ B, (fun σ : V → Bool => σ x) ⁻¹' {true} := by
    ext σ
    simp [Parisi.pinEvent]
  rw [h]
  exact MeasurableSet.biInter B.countable_toSet fun x _ =>
    (measurable_pi_apply x) (measurableSet_singleton true)

private def avoidRect {V : Type} (B : Finset V) (k : ℕ) : Set (Fin k → (V → Bool)) :=
  Set.pi univ fun _ : Fin k => (Parisi.pinEvent B)ᶜ

private lemma psEMisses_eq_indicator {d : Dim} {L : Side} (B : Finset (Parisi.Torus d L))
    {k : ℕ} (v : Fin k → Parisi.Spin (Parisi.Torus d L)) :
    Parisi.psEMisses B v = (avoidRect B k).indicator (fun _ => (1:ℝ)) v := by
  unfold Parisi.psEMisses
  split_ifs with h
  · have hm : v ∈ avoidRect B k := Set.mem_univ_pi.mpr fun j => h j
    rw [indicator_of_mem hm]
  · have hm : v ∉ avoidRect B k := fun hm' => h fun j => Set.mem_univ_pi.mp hm' j
    rw [indicator_of_notMem hm]

private lemma indicator_comp_one {X Y : Type} (π : X → Y) (D : Set Y) (x : X) :
    D.indicator (fun _ => (1:ℝ)) (π x) = (π ⁻¹' D).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : π x ∈ D
  · rw [indicator_of_mem h, indicator_of_mem (show x ∈ π ⁻¹' D from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ π ⁻¹' D from h)]

public theorem PsEFresh : Parisi.PsEFreshStatement := by
  intro rep d L G B n k r
  unfold Parisi.Contracts.ReplicasStatement at rep
  have hrep := (rep.1 (Parisi.Spin (Parisi.Torus d L))).2
  have hr : Function.Injective r := fun a b h => Fin.ext (Nat.add_left_cancel h)
  have hπ : Measurable (fun σ : ℕ → Parisi.Spin (Parisi.Torus d L) => Parisi.sampleAt σ r) :=
    Measurable.of_eval fun j => measurable_pi_apply (r j)
  have hD : MeasurableSet (avoidRect B k) :=
    MeasurableSet.univ_pi fun _ => (measurableSet_pinEvent B).compl
  have hS : MeasurableSet ((fun σ : ℕ → Parisi.Spin (Parisi.Torus d L) =>
      Parisi.sampleAt σ r) ⁻¹' avoidRect B k) := hπ hD
  have hfun : (fun σ : ℕ → Parisi.Spin (Parisi.Torus d L) => Parisi.psEMisses B (Parisi.sampleAt σ r))
      = ((fun σ : ℕ → Parisi.Spin (Parisi.Torus d L) => Parisi.sampleAt σ r) ⁻¹' avoidRect B k).indicator
          (fun _ => (1:ℝ)) := by
    funext σ
    rw [psEMisses_eq_indicator]
    exact indicator_comp_one (fun σ : ℕ → Parisi.Spin (Parisi.Torus d L) => Parisi.sampleAt σ r)
      (avoidRect B k) σ
  have hint : Integrable (fun σ => Parisi.psEMisses B (Parisi.sampleAt σ r))
      (Parisi.replicas G).toMeasure := by
    rw [hfun]
    exact (integrable_const (1:ℝ)).indicator hS
  have hpre : (Parisi.replicas G).toMeasure.real
      ((fun σ : ℕ → Parisi.Spin (Parisi.Torus d L) => Parisi.sampleAt σ r) ⁻¹' avoidRect B k) =
      ((Parisi.replicas G).map (fun σ => Parisi.sampleAt σ r)).toMeasure.real (avoidRect B k) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (map_measureReal_apply hπ hD).symm
  have hval : ((Parisi.replicas G).map (fun σ => Parisi.sampleAt σ r)).toMeasure.real
      (avoidRect B k) = (1 - G.toMeasure.real (Parisi.pinEvent B)) ^ k := by
    rw [hrep G k r hr, measureReal_def]
    unfold avoidRect
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← measureReal_def, probReal_compl_eq_one_sub (measurableSet_pinEvent B)]
  have hmean : Parisi.replicaEval G r (Parisi.psEMisses B) =
      (1 - G.toMeasure.real (Parisi.pinEvent B)) ^ k := by
    unfold Parisi.replicaEval
    rw [hfun, integral_indicator_const (1:ℝ) hS, smul_eq_mul, mul_one, hpre, hval]
  exact ⟨hint, hmean⟩

end Parisi.PinSeries.Proofs
