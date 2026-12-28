module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

open MeasureTheory

private lemma pad_measurable {d : Parisi.Dim} {L : Parisi.Side} (n : ℕ) :
    Measurable (Parisi.ColumnSwap.pad (d := d) (L := L) (n := n)) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j ∈ Finset.range n
  · have e : (fun a : Parisi.ColumnSwap.Slots d L n => Parisi.ColumnSwap.pad a j)
        = fun a => a ⟨j, h⟩ := by
      funext a
      simp [Parisi.ColumnSwap.pad, h]
    rw [e]
    exact measurable_pi_apply _
  · have e : (fun a : Parisi.ColumnSwap.Slots d L n => Parisi.ColumnSwap.pad a j)
        = fun _ => fun _ => true := by
      funext a
      simp [Parisi.ColumnSwap.pad, h]
    rw [e]
    exact measurable_const

private lemma pi_real_singleton {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    (G : Parisi.Law (Parisi.Spin (Parisi.Torus d L)))
    (a : Parisi.ColumnSwap.Slots d L n) :
    (Measure.pi fun _ : ↥(Finset.range n) => G.toMeasure).real {a} =
      Parisi.ColumnSwap.weight G a := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

public theorem csInner : Parisi.csInnerStatement := by
  unfold Parisi.csInnerStatement
  intro hR d L G n f hf
  unfold Parisi.csRestrictedStatement at hR
  obtain ⟨hmeas, hdep, hint⟩ := hR n f hf
  refine ⟨hint G, ?_⟩
  have hrep : (Parisi.replicas G).toMeasure
      = Measure.infinitePi (fun _ : ℕ => G.toMeasure) := rfl
  have hmg : Measurable (fun y : Parisi.ColumnSwap.Slots d L n =>
      f (Parisi.ColumnSwap.pad y)) :=
    hmeas.comp (pad_measurable n)
  calc ∫ σ, f σ ∂(Parisi.replicas G).toMeasure
      = ∫ σ, (fun y : Parisi.ColumnSwap.Slots d L n => f (Parisi.ColumnSwap.pad y))
          ((Finset.range n).restrict σ)
          ∂(Measure.infinitePi (fun _ : ℕ => G.toMeasure)) := by
        rw [hrep]
        exact integral_congr_ae (ae_of_all _ fun σ => hdep σ)
    _ = ∫ y, f (Parisi.ColumnSwap.pad y)
          ∂(Measure.pi fun _ : ↥(Finset.range n) => G.toMeasure) :=
        integral_restrict_infinitePi (μ := fun _ : ℕ => G.toMeasure) hmg.aestronglyMeasurable
    _ = ∑ a : Parisi.ColumnSwap.Slots d L n,
          (Measure.pi fun _ : ↥(Finset.range n) => G.toMeasure).real {a} •
            f (Parisi.ColumnSwap.pad a) :=
        integral_fintype (Integrable.of_finite)
    _ = ∑ a : Parisi.ColumnSwap.Slots d L n,
          Parisi.ColumnSwap.weight G a * f (Parisi.ColumnSwap.pad a) :=
        Finset.sum_congr rfl fun a _ => by
          simp only [pi_real_singleton, smul_eq_mul]

end Parisi.ColumnSwap.Proofs
