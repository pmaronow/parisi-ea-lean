module
public import Parisi.NormalRealization.Statements.Factor

namespace Parisi.NormalRealization.Proofs

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma sqrt_continuousOn_psd :
    ContinuousOn (CFC.sqrt : Matrix I I ℝ → Matrix I I ℝ) {A | A.PosSemidef} := by
  have h := CFC.continuousOn_sqrt (A := Matrix I I ℝ)
  have hset : {A : Matrix I I ℝ | A.PosSemidef} = {A | 0 ≤ A} :=
    Set.ext fun A => Matrix.nonneg_iff_posSemidef.symm
  rw [hset]
  exact h

private lemma sqrt_entry_continuousOn_psd (i j : I) :
    ContinuousOn (fun A : Matrix I I ℝ => CFC.sqrt A i j) {A | A.PosSemidef} :=
  (continuous_id.matrix_elem i j).comp_continuousOn sqrt_continuousOn_psd

private lemma sqrt_table_continuousOn_psd :
    ContinuousOn (fun A : Matrix I I ℝ => fun i j => CFC.sqrt A i j) {A | A.PosSemidef} :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => sqrt_entry_continuousOn_psd i j

private lemma sqrt_table_measurable :
    Measurable (fun A : Matrix I I ℝ => fun i j => CFC.sqrt A i j) :=
  Measurable.of_eval fun i =>
    Measurable.of_eval fun j =>
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (CFC.measurable_sqrt (A := Matrix I I ℝ)))

public theorem nrSqrtRegular : Parisi.nrSqrtRegularStatement := by
  intro I _ _
  dsimp only
  exact ⟨sqrt_table_continuousOn_psd, sqrt_table_measurable⟩

end Parisi.NormalRealization.Proofs
