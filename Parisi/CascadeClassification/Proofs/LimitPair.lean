module
public import Parisi.CascadeClassification.Statements.Approximation

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory Filter Set Topology

private lemma signed_spinArray_eq (z : OAI.IsingPerceptron.JointArray) :
    Parisi.signed (OAI.IsingPerceptron.spinArray z 0 1) = project z 0 1 := by
  unfold Parisi.signed
  exact Set.projIcc_val _ ((z (0, 1)).1)

private lemma signed_embed_eq (t : UnitQ) :
    Parisi.signed t.val = Parisi.embed t := by
  have hmem : t.val ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [t.2.1], t.2.2⟩
  unfold Parisi.signed
  rw [Set.projIcc_of_mem _ hmem]
  rfl

private lemma measurable_signed : Measurable Parisi.signed := by
  unfold Parisi.signed
  exact continuous_projIcc.measurable

private lemma measurable_cell01 : Measurable (fun R : Arr => R 0 1) :=
  (measurable_pi_apply 1).comp (measurable_pi_apply 0)

private lemma measurable_spin01 :
    Measurable (fun z : OAI.IsingPerceptron.JointArray => OAI.IsingPerceptron.spinArray z 0 1) := by
  unfold OAI.IsingPerceptron.spinArray
  fun_prop

public theorem LimitPair : Parisi.CascadeClassification.LimitPairStatement := by
  unfold Parisi.CascadeClassification.LimitPairStatement
  intro _hB hP ν μ hμ
  have hpc : Continuous project := hP
  have hpm : Measurable project := hpc.measurable
  obtain ⟨q, hq, φ, hφ, ht⟩ := hμ
  have hreal := OAI.IsingPerceptron.cascadeCompact_limit_pairLaw hq.1 hq.2.1
    hφ.tendsto_atTop ht
  have key : (μ.toMeasure.map (fun z => Parisi.signed (OAI.IsingPerceptron.spinArray z 0 1)))
      = ν.toMeasure.map Parisi.embed := by
    have h1 : μ.toMeasure.map (fun z => Parisi.signed (OAI.IsingPerceptron.spinArray z 0 1))
        = ((μ.toMeasure).map (fun z => OAI.IsingPerceptron.spinArray z 0 1)).map Parisi.signed := by
      rw [Measure.map_map measurable_signed measurable_spin01]
      rfl
    rw [h1, hreal, hq.2.2, Measure.map_map measurable_signed measurable_subtype_coe]
    congr 1
    funext t
    exact signed_embed_eq t
  apply Subtype.ext
  change (μ.toMeasure.map project).map (fun R : Arr => R 0 1) = ν.toMeasure.map Parisi.embed
  rw [Measure.map_map measurable_cell01 hpm]
  have hc : ((fun R : Arr => R 0 1) ∘ project)
      = fun z => Parisi.signed (OAI.IsingPerceptron.spinArray z 0 1) := by
    funext z
    exact (signed_spinArray_eq z).symm
  rw [hc]
  exact key

end Parisi.CascadeClassification.Proofs
