module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

open Parisi MeasureTheory

private lemma pad_restrict_agree {d : Dim} {L : Side} (n : ℕ) (σ : Parisi.Spatial.Config d L) :
    ∀ i < n, σ i = Parisi.ColumnSwap.pad ((Finset.range n).restrict σ) i := by
  intro i hi
  simp [Parisi.ColumnSwap.pad, Finset.restrict, hi]

private lemma first_pad_eq {d : Dim} {L : Side} {n : ℕ} {f : Parisi.Spatial.Config d L → ℝ}
    (hf : Parisi.Spatial.First n f) (σ : Parisi.Spatial.Config d L) :
    f σ = f (Parisi.ColumnSwap.pad ((Finset.range n).restrict σ)) :=
  hf σ _ (pad_restrict_agree n σ)

private lemma restrict_measurable (d : Dim) (L : Side) (n : ℕ) :
    Measurable (fun σ : Parisi.Spatial.Config d L => (Finset.range n).restrict σ) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

private lemma first_measurable {d : Dim} {L : Side} {n : ℕ} {f : Parisi.Spatial.Config d L → ℝ}
    (hf : Parisi.Spatial.First n f) : Measurable f := by
  have hfac : f = fun σ => f (Parisi.ColumnSwap.pad ((Finset.range n).restrict σ)) :=
    funext fun σ => first_pad_eq hf σ
  rw [hfac]
  exact (measurable_of_finite
    (fun a : Parisi.ColumnSwap.Slots d L n => f (Parisi.ColumnSwap.pad a))).comp
    (restrict_measurable d L n)

private lemma first_integrable {d : Dim} {L : Side} {n : ℕ}
    {f : Parisi.Spatial.Config d L → ℝ} (hf : Parisi.Spatial.First n f)
    (G : Parisi.Law (Parisi.Spin (Parisi.Torus d L))) :
    Integrable f (Parisi.replicas G).toMeasure := by
  obtain ⟨M, hM⟩ :=
    (Set.finite_range fun a : Parisi.ColumnSwap.Slots d L n =>
      |f (Parisi.ColumnSwap.pad a)|).bddAbove
  refine Integrable.mono' (integrable_const M) (first_measurable hf).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  show ‖f σ‖ ≤ M
  rw [first_pad_eq hf σ, Real.norm_eq_abs]
  exact hM ⟨(Finset.range n).restrict σ, rfl⟩

public theorem csRestricted : Parisi.csRestrictedStatement := by
  intro d L n f hf
  exact ⟨first_measurable hf, fun σ => first_pad_eq hf σ, fun G => first_integrable hf G⟩

end Parisi.ColumnSwap.Proofs
