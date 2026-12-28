module
public import Parisi.PinnedPairing.Statements.Expectations

namespace Parisi.PinnedPairing.Proofs

private lemma norm_ppInner_le {d : Parisi.Dim} {L : Parisi.Side} (U : Parisi.Spatial.Test d L)
    (M : ℝ) (hM : ∀ σ, |U σ| ≤ M) (G : Parisi.Law (Parisi.Spin (Parisi.Torus d L))) :
    ‖Parisi.ppInner U G‖ ≤ M := by
  have hb : ∀ σ, ‖U σ‖ ≤ M := fun σ => by
    rw [Real.norm_eq_abs]
    exact hM σ
  unfold Parisi.ppInner
  calc ‖∫ σ, U σ ∂(Parisi.replicas G).toMeasure‖
      ≤ M * (Parisi.replicas G).toMeasure.real Set.univ :=
        MeasureTheory.norm_integral_le_of_norm_le_const (MeasureTheory.ae_of_all _ hb)
    _ = M := by rw [MeasureTheory.probReal_univ, mul_one]

private lemma isFiniteMeasure_ambient (d : Parisi.Dim) (L : Parisi.Side) :
    MeasureTheory.IsFiniteMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

public theorem ppIntegrals : Parisi.ppIntegralsStatement := by
  unfold Parisi.ppIntegralsStatement
  intro d L p i B U hA hU hbd hIn
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨-, -, -, -, -, hCP, -, -⟩ := hA
  have hLaw : Measurable (Parisi.ppLaw p i B) := by
    unfold Parisi.ppLaw
    exact (hCP _ _ B).1
  have hAmb : MeasureTheory.IsFiniteMeasure (Parisi.Spatial.ambient d L) :=
    isFiniteMeasure_ambient d L
  have hbU : ∀ σ, ‖U σ‖ ≤ M := fun σ => by
    rw [Real.norm_eq_abs]
    exact hM σ
  have hMeas : Measurable (fun ω => Parisi.ppInner U (Parisi.ppLaw p i B ω)) :=
    hIn.comp hLaw
  refine ⟨fun G => MeasureTheory.Integrable.of_bound hU.aestronglyMeasurable M
    (MeasureTheory.ae_of_all _ hbU), ?_⟩
  exact MeasureTheory.Integrable.of_bound hMeas.aestronglyMeasurable M
    (MeasureTheory.ae_of_all _ fun ω => norm_ppInner_le U M hM _)

end Parisi.PinnedPairing.Proofs
