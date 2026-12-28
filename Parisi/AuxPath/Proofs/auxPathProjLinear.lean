module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma lin_sub_eq {I : Type} [Fintype I] (b x y : I → ℝ) :
    Parisi.Local.lin b x - Parisi.Local.lin b y = ∑ i, b i * (x i - y i) := by
  unfold Parisi.Local.lin
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma lin_lip {I : Type} [Fintype I] (b : I → ℝ) :
    Parisi.Local.lip (Real.sqrt (Parisi.Local.sqNorm b)) (Parisi.Local.lin b) := by
  unfold Parisi.Local.lip
  intro x y
  have hsq : Real.sqrt (Parisi.Local.sqNorm b) ^ 2 = Parisi.Local.sqNorm b :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (b i))
  rw [hsq, lin_sub_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun i => x i - y i)

private lemma lin_moment {I : Type} [Fintype I] [DecidableEq I] (Q : Law (I → ℝ))
    (hB : Parisi.Contracts.BrascampStatement) (hQ : Parisi.Local.strongLaw 1 Q)
    (b : I → ℝ) :
    Integrable (fun z => Parisi.Local.lin b z ^ 2) Q.toMeasure ∧
      Parisi.varOf Q (Parisi.Local.lin b) ≤ Parisi.Local.sqNorm b := by
  unfold Parisi.Contracts.BrascampStatement at hB
  obtain ⟨_, h2⟩ := hB I Q 1 one_pos hQ
  obtain ⟨hint, hvar⟩ :=
    h2 (Real.sqrt (Parisi.Local.sqNorm b)) (Parisi.Local.lin b) (Real.sqrt_nonneg _)
      (lin_lip b)
  have hsq : Real.sqrt (Parisi.Local.sqNorm b) ^ 2 = Parisi.Local.sqNorm b :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (b i))
  refine ⟨hint, ?_⟩
  rw [one_mul, hsq] at hvar
  exact hvar

private lemma lin_single {I : Type} [Fintype I] [DecidableEq I] (i : I) (z : I → ℝ) :
    Parisi.Local.lin (Pi.single i 1) z = z i := by
  unfold Parisi.Local.lin
  simp [Pi.single_apply]

private lemma coord_integrable {I : Type} [Fintype I] [DecidableEq I] (Q : Law (I → ℝ))
    (hB : Parisi.Contracts.BrascampStatement) (hQ : Parisi.Local.strongLaw 1 Q)
    (i : I) : Integrable (fun z : I → ℝ => z i) Q.toMeasure := by
  have hsq : Integrable (fun z : I → ℝ => z i ^ 2) Q.toMeasure := by
    have h := (lin_moment Q hB hQ (Pi.single i 1)).1
    simpa only [lin_single] using h
  have hmeas : AEStronglyMeasurable (fun z : I → ℝ => z i) Q.toMeasure :=
    (measurable_pi_apply i).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq hmeas).2 hsq).integrable one_le_two

public theorem auxPathProjLinear : Parisi.auxPathProjLinearStatement := by
  unfold Parisi.auxPathProjLinearStatement
  intro hB I _ _ Q hQ
  exact ⟨fun i => coord_integrable Q hB hQ i, fun b => lin_moment Q hB hQ b⟩

end Parisi.AuxPath.Proofs
