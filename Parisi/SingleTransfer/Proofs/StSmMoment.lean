module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory ProbabilityTheory

private lemma stSm_lin_memLp (I : Type) [Fintype I] (v : I → ℝ)
    (hmap : (iid I).toMeasure.map (Parisi.Local.lin v) =
      gaussianReal 0 (Parisi.Local.sqNorm v).toNNReal) :
    MemLp (Parisi.Local.lin v) 2 (iid I).toMeasure := by
  have hcont : Continuous (Parisi.Local.lin v) := by
    unfold Parisi.Local.lin
    exact continuous_finsetSum Finset.univ
      (fun i _ => continuous_const.mul (continuous_apply i))
  have hm : AEMeasurable (Parisi.Local.lin v) (iid I).toMeasure :=
    hcont.measurable.aemeasurable
  have hg : MemLp id 2 ((iid I).toMeasure.map (Parisi.Local.lin v)) := by
    rw [hmap]
    exact memLp_id_gaussianReal' 2 (by simp)
  exact hg.comp_of_map hm

private lemma stSm_lin_self (I : Type) [Fintype I] (v : I → ℝ) :
    Parisi.Local.lin v v = Parisi.Local.sqNorm v := by
  simp [Parisi.Local.lin, Parisi.Local.sqNorm, pow_two]

public theorem StSmMoment : Parisi.StSmMomentStatement := by
  unfold Parisi.StSmMomentStatement
  intro hG I _ v
  obtain ⟨hmap, hcross⟩ := hG.2.2.2.1 I v v
  have hL : MemLp (Parisi.Local.lin v) 2 (iid I).toMeasure := stSm_lin_memLp I v hmap
  have hint : Integrable (Parisi.Local.lin v) (iid I).toMeasure :=
    hL.integrable (by norm_num)
  have hsq : Integrable (fun y => Parisi.Local.lin v y ^ 2) (iid I).toMeasure :=
    hL.integrable_sq
  refine ⟨hint, hsq, ?_⟩
  have e1 : (fun y => Parisi.Local.lin v y ^ 2) =
      fun y => Parisi.Local.lin v y * Parisi.Local.lin v y := by
    funext y
    rw [pow_two]
  rw [e1, hcross, stSm_lin_self]

end Parisi.SingleTransfer.Proofs
