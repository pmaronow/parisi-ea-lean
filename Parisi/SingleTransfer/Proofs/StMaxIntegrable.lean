module
public import Parisi.SingleTransfer.Statements.Comparison

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.Spatial

private lemma stMax_section_measurable {d : Dim} {L : Side} {f : ST.Obs d L}
    (hf : Measurable (Function.uncurry f)) (σ : Spin (Torus d L)) :
    Measurable (fun w : ST.W d L => |f w σ|) := by
  have h1 : Measurable (fun w : ST.W d L => f w σ) :=
    hf.comp (measurable_id.prodMk measurable_const)
  exact continuous_abs.measurable.comp h1

private lemma stMax_measurable {d : Dim} {L : Side} {f : ST.Obs d L}
    (hf : Measurable (Function.uncurry f)) : Measurable (ST.mx f) := by
  have h : ST.mx f = fun w =>
      (Finset.univ.sup' Finset.univ_nonempty (fun σ : Spin (Torus d L) => fun w' => |f w' σ|)) w := by
    funext w
    rw [Finset.sup'_apply]
    rfl
  rw [h]
  exact Finset.measurable_sup' Finset.univ_nonempty
    (fun σ _ => stMax_section_measurable hf σ)

private lemma stMax_mu_prob (d : Dim) (L : Side) : IsProbabilityMeasure (ST.μ d L) := by
  unfold ST.μ
  infer_instance

private lemma stMax_tree_prob (d : Dim) (L : Side) : IsProbabilityMeasure (treeLaw d L) := by
  unfold treeLaw Parisi.Cascade.markedLaw
  infer_instance

public theorem StMaxIntegrable : Parisi.StMaxIntegrableStatement := by
  intro d L f hf hsq
  have hm : Measurable (ST.mx f) := stMax_measurable hf
  have hP : IsProbabilityMeasure (ST.μ d L) := stMax_mu_prob d L
  have hT : IsProbabilityMeasure (treeLaw d L) := stMax_tree_prob d L
  have hmem : MemLp (ST.mx f) 2 (ST.μ d L) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq
  have hint : Integrable (ST.mx f) (ST.μ d L) := hmem.integrable one_le_two
  refine ⟨hm, ?_⟩
  show Integrable (fun e : Env d L => ST.mx f e.1) ((ST.μ d L).prod (treeLaw d L))
  exact hint.comp_fst (treeLaw d L)

end Parisi.SingleTransfer.Proofs
