module
public import Parisi.Factor.Statements.Width

namespace Parisi.Factor.Proofs

open MeasureTheory ProbabilityTheory

private lemma lin_measurable_fn (I : Type) [Fintype I] (a : I → ℝ) :
    Measurable (Parisi.Local.lin a) := by
  unfold Parisi.Local.lin
  fun_prop

private lemma lin_self_eq_sqNorm (I : Type) [Fintype I] (a : I → ℝ) :
    Parisi.Local.lin a a = Parisi.Local.sqNorm a := by
  unfold Parisi.Local.lin Parisi.Local.sqNorm
  simp [sq]

public theorem faNormalSq : Parisi.faNormalSqStatement := by
  unfold Parisi.faNormalSqStatement
  intro h I hI a
  unfold Parisi.Contracts.GaussianStatement at h
  have hG := h.2.2.2.1 I a a
  obtain ⟨hmap, hint⟩ := hG
  have hmeas : Measurable (Parisi.Local.lin a) := lin_measurable_fn I a
  refine ⟨?_, ?_⟩
  · have hid : MemLp id 2 ((iid I).toMeasure.map (Parisi.Local.lin a)) := by
      rw [hmap]
      exact memLp_id_gaussianReal' 2 (by norm_num)
    have hcomp : MemLp (id ∘ Parisi.Local.lin a) 2 (iid I).toMeasure :=
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hmeas.aemeasurable).1 hid
    exact hcomp
  · have hfun : (fun g => Parisi.Local.lin a g ^ 2) =
        fun g => Parisi.Local.lin a g * Parisi.Local.lin a g :=
      funext fun g => sq _
    rw [hfun, hint, lin_self_eq_sqNorm]

end Parisi.Factor.Proofs
