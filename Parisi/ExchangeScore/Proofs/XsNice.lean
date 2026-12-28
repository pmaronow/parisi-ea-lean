module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory

private def restrictSlots {d : Dim} {L : Side} (n : ℕ) (σ : Parisi.Spatial.Config d L) :
    Fin n → Parisi.Spin (Parisi.Torus d L) :=
  fun i => σ i.val

private lemma measurable_restrictSlots {d : Dim} {L : Side} (n : ℕ) :
    Measurable (restrictSlots (d := d) (L := L) n) :=
  Measurable.of_eval fun i : Fin n => measurable_pi_apply (i : ℕ)

private lemma first_eq_extend {d : Dim} {L : Side} {n : ℕ} {U : Parisi.Spatial.Test d L}
    (hU : Parisi.Spatial.First n U) (σ : Parisi.Spatial.Config d L) :
    U σ = U (Parisi.xsExtend (restrictSlots n σ)) := by
  apply hU
  intro i hi
  simp [Parisi.xsExtend, restrictSlots, hi]

private lemma measurable_first {d : Dim} {L : Side} {n : ℕ} {U : Parisi.Spatial.Test d L}
    (hU : Parisi.Spatial.First n U) : Measurable U := by
  have hfun : U = fun σ => U (Parisi.xsExtend (restrictSlots n σ)) :=
    funext fun σ => first_eq_extend hU σ
  rw [hfun]
  exact (measurable_of_finite (fun c : Fin n → Parisi.Spin (Parisi.Torus d L) =>
    U (Parisi.xsExtend c))).comp (measurable_restrictSlots n)

private lemma bounded_first {d : Dim} {L : Side} {n : ℕ} {U : Parisi.Spatial.Test d L}
    (hU : Parisi.Spatial.First n U) : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ, |U σ| ≤ M := by
  refine ⟨∑ c : Fin n → Parisi.Spin (Parisi.Torus d L), |U (Parisi.xsExtend c)|,
    Finset.sum_nonneg fun c _ => abs_nonneg _, ?_⟩
  intro σ
  rw [first_eq_extend hU σ]
  exact Finset.single_le_sum (f := fun c : Fin n → Parisi.Spin (Parisi.Torus d L) =>
    |U (Parisi.xsExtend c)|) (fun c _ => abs_nonneg _) (Finset.mem_univ _)

private lemma integrable_first {d : Dim} {L : Side} {n : ℕ} {U : Parisi.Spatial.Test d L}
    (hU : Parisi.Spatial.First n U) (G : Parisi.Law (Parisi.XsSpin d L)) :
    Integrable U (Parisi.replicas G).toMeasure := by
  obtain ⟨M, _, hM⟩ := bounded_first hU
  exact Integrable.of_bound (measurable_first hU).aestronglyMeasurable M
    (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hM σ)

public theorem XsNice : Parisi.XsNiceStatement := by
  unfold Parisi.XsNiceStatement Parisi.xsNice
  intro d L n U hU
  exact ⟨measurable_first hU, bounded_first hU, fun G => integrable_first hU G⟩

end Parisi.ExchangeScore.Proofs
