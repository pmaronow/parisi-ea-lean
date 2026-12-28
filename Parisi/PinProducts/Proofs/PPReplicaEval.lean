module
public import Parisi.PinProducts.Statements.Observables
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Parisi.PinProducts.Proofs

open MeasureTheory Parisi Parisi.Spatial

variable {d : Dim} {L : Side} {k : ℕ}

private def fam (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)) :
    Fin (k + 1) → Spin (Torus d L) → ℝ :=
  fun i => Fin.lastCases (motive := fun _ => Spin (Torus d L) → ℝ)
    (character last) (fun l => character (T l)) i

private lemma fam_last (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)) :
    fam T last (Fin.last k) = character last := by
  simp [fam]

private lemma fam_castSucc (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L))
    (l : Fin k) : fam T last (Fin.castSucc l) = character (T l) := by
  simp [fam]

private lemma chars_eq (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L))
    (σ : ℕ → Spin (Torus d L)) :
    PP.chars T last σ =
      ∏ i : Fin (k + 1), fam T last i (sampleAt σ (fun l : Fin (k + 1) => l.val) i) := by
  rw [Fin.prod_univ_castSucc]
  simp only [PP.chars, sampleAt, fam_last, fam_castSucc, Fin.val_castSucc, Fin.val_last]
  rw [mul_comm]

private lemma sample_measurable :
    Measurable (fun σ : ℕ → Spin (Torus d L) => sampleAt σ (fun l : Fin (k + 1) => l.val)) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

private lemma prod_measurable (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)) :
    Measurable (fun x : Fin (k + 1) → Spin (Torus d L) => ∏ i, fam T last i (x i)) :=
  measurable_of_finite _

private lemma replica_eval_core (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L))
    (g : Law (Spin (Torus d L)))
    (h1 : ((replicas g).map (fun σ => sampleAt σ (fun l : Fin (k + 1) => l.val))).toMeasure =
      Measure.pi (fun _ : Fin (k + 1) => g.toMeasure))
    (h2 : ∀ A : Finset (Torus d L), (∫ σ, character A σ ∂g.toMeasure) = PP.avg g A) :
    Integrable (PP.chars T last) (replicas g).toMeasure ∧
      (∫ σ, PP.chars T last σ ∂(replicas g).toMeasure) = PP.means T last g := by
  have hmap : Measure.map (fun σ : ℕ → Spin (Torus d L) => sampleAt σ (fun l : Fin (k + 1) => l.val))
      (replicas g).toMeasure = Measure.pi (fun _ : Fin (k + 1) => g.toMeasure) := h1
  have hchars : PP.chars T last =
      (fun x : Fin (k + 1) → Spin (Torus d L) => ∏ i, fam T last i (x i)) ∘
        (fun σ : ℕ → Spin (Torus d L) => sampleAt σ (fun l : Fin (k + 1) => l.val)) :=
    funext (chars_eq T last)
  have hint : Integrable (fun x : Fin (k + 1) → Spin (Torus d L) => ∏ i, fam T last i (x i))
      (Measure.pi (fun _ : Fin (k + 1) => g.toMeasure)) := Integrable.of_finite
  have hInt : Integrable (PP.chars T last) (replicas g).toMeasure := by
    rw [hchars]
    refine (integrable_map_measure (prod_measurable T last).aestronglyMeasurable
      (sample_measurable (k := k)).aemeasurable).mp ?_
    rw [hmap]
    exact hint
  have hcalc : (∫ σ, PP.chars T last σ ∂(replicas g).toMeasure) =
      ∫ x, (∏ i, fam T last i (x i)) ∂(Measure.pi (fun _ : Fin (k + 1) => g.toMeasure)) := by
    rw [← hmap, integral_map (sample_measurable (k := k)).aemeasurable
      (prod_measurable T last).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun σ => chars_eq T last σ)
  have hprod : (∫ x, (∏ i, fam T last i (x i))
      ∂(Measure.pi (fun _ : Fin (k + 1) => g.toMeasure))) =
      ∏ i, ∫ x, fam T last i x ∂g.toMeasure :=
    integral_fintype_prod_eq_prod (fun i x => fam T last i x)
  refine ⟨hInt, ?_⟩
  rw [hcalc, hprod, Fin.prod_univ_castSucc]
  simp only [fam_last, fam_castSucc, h2]
  unfold PP.means
  rw [mul_comm]

public theorem PPReplicaEval : Parisi.PPReplicaEvalStatement := by
  intro d L k T last g h1 h2
  exact replica_eval_core T last g h1 h2

end Parisi.PinProducts.Proofs
