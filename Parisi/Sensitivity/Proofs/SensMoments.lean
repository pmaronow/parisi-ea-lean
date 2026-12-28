module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq (I : Type) :
    (Parisi.iid I).toMeasure = Measure.infinitePi (fun _ : I => gaussianReal 0 1) := rfl

private lemma coord_memLp (I : Type) (i : I) :
    MemLp (fun z : I → ℝ => z i) 2 (Parisi.iid I).toMeasure := by
  rw [iid_toMeasure_eq]
  have hid : MemLp id 2 (gaussianReal (0 : ℝ) 1) := memLp_id_gaussianReal' 2 (by simp)
  exact hid.comp_measurePreserving (measurePreserving_eval_infinitePi _ i)

private lemma coord_integrable (I : Type) (i : I) :
    Integrable (fun z : I → ℝ => z i) (Parisi.iid I).toMeasure :=
  (coord_memLp I i).integrable (by norm_num)

private lemma coord_sq_integrable (I : Type) (i : I) :
    Integrable (fun z : I → ℝ => z i ^ 2) (Parisi.iid I).toMeasure :=
  (coord_memLp I i).integrable_sq

private lemma sqNorm_integrable (I : Type) [Fintype I] :
    Integrable (Parisi.Local.sqNorm (I := I)) (Parisi.iid I).toMeasure := by
  have hsum : Integrable (fun z : I → ℝ => ∑ i ∈ Finset.univ, z i ^ 2) (Parisi.iid I).toMeasure :=
    integrable_finsetSum Finset.univ (f := fun i (z : I → ℝ) => z i ^ 2)
      (fun i _ => coord_sq_integrable I i)
  exact hsum

public theorem SensMoments : Parisi.SensMomentsStatement := by
  intro I hI
  exact ⟨fun i => coord_integrable I i, sqNorm_integrable I⟩

end Parisi.Sensitivity.Proofs
