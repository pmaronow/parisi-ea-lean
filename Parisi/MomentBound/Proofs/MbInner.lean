module
public import Parisi.MomentBound.Statements.Law
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Parisi.MomentBound.Proofs

open MeasureTheory Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private def mbProj (σ : Config d L) : MbPair d L := (σ 0, σ 1)

private def mbTestOn (U : Test d L) : MbPair d L → ℝ := fun q => U (mbFill q)

private lemma mbProj_measurable : Measurable (mbProj (d := d) (L := L)) := by
  unfold mbProj
  fun_prop

private lemma mbFill_proj_apply (σ : Config d L) {i : ℕ} (hi : i < 2) :
    mbFill (mbProj σ) i = σ i := by
  interval_cases i <;> simp [mbFill, mbProj]

private lemma test_eq_on_proj (U : Test d L) (hU : Parisi.Spatial.First 2 U) (σ : Config d L) :
    U σ = mbTestOn U (mbProj σ) :=
  hU σ (mbFill (mbProj σ)) fun _ hi => (mbFill_proj_apply σ hi).symm

private lemma replicas_map_proj (G : Law (Spin (Torus d L))) :
    (replicas G).toMeasure.map mbProj = G.toMeasure.prod G.toMeasure :=
  Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => G.toMeasure) (i := 0) (j := 1)
    (by norm_num)

private lemma mb_key (G : Law (Spin (Torus d L))) (U : Test d L)
    (hU : Parisi.Spatial.First 2 U) :
    Measurable U ∧ Integrable U (replicas G).toMeasure ∧
      (∫ σ, U σ ∂(replicas G).toMeasure) = ∑ q, mbMass G q * U (mbFill q) := by
  have hgm : Measurable (mbTestOn (d := d) (L := L) U) := measurable_of_finite _
  have hgi : Integrable (mbTestOn (d := d) (L := L) U) (G.toMeasure.prod G.toMeasure) :=
    Integrable.of_finite
  have hfun : U = mbTestOn U ∘ mbProj := funext fun σ => test_eq_on_proj U hU σ
  have hUm : Measurable U := by
    rw [hfun]
    exact hgm.comp mbProj_measurable
  have hUi : Integrable U (replicas G).toMeasure := by
    have h : Integrable (mbTestOn U) ((replicas G).toMeasure.map mbProj) := by
      rw [replicas_map_proj]
      exact hgi
    rw [hfun]
    exact h.comp_measurable mbProj_measurable
  refine ⟨hUm, hUi, ?_⟩
  have h1 : (∫ σ, U σ ∂(replicas G).toMeasure) =
      ∫ σ, mbTestOn U (mbProj σ) ∂(replicas G).toMeasure :=
    integral_congr_ae (ae_of_all _ fun σ => test_eq_on_proj U hU σ)
  have h2 : ∫ q, mbTestOn U q ∂((replicas G).toMeasure.map mbProj) =
      ∫ σ, mbTestOn U (mbProj σ) ∂(replicas G).toMeasure :=
    integral_map mbProj_measurable.aemeasurable hgm.aestronglyMeasurable
  rw [replicas_map_proj] at h2
  rw [h1, ← h2, integral_fintype hgi]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨a, b⟩ := q
  have hm : (G.toMeasure.prod G.toMeasure).real {(a, b)} =
      G.toMeasure.real {a} * G.toMeasure.real {b} := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  simp only [smul_eq_mul, hm, mbTestOn, mbMass]

public theorem MbInner : Parisi.MbInnerStatement := by
  intro d L
  exact fun G U hU => mb_key G U hU

end Parisi.MomentBound.Proofs
