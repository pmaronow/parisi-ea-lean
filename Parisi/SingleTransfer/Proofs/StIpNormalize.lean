module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set
open Parisi.ST.Ip

private lemma abs_le_three_halves_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |s| ≤ 3 / 2 :=
  abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma measurable_expWeight {Ω : Type} [MeasurableSpace Ω] {H T : Ω → ℝ}
    (s : ℝ) (hH : Measurable H) (hT : Measurable T) :
    Measurable (fun x => Real.exp (H x + s * T x)) := by
  fun_prop

public theorem StIpNormalize : Parisi.StIpNormalizeStatement := by
  unfold Parisi.StIpNormalizeStatement
  intro Ω _ ν H T hE hD s hs
  obtain ⟨hν, hH, hT, _, _⟩ := hE
  obtain ⟨g, hg, hbd⟩ := hD
  have hsa : |s| ≤ 3 / 2 := abs_le_three_halves_of_mem_Icc hs
  have hwm : Measurable (fun x => Real.exp (H x + s * T x)) :=
    measurable_expWeight s hH hT

  have hint : Integrable (weight H T s) ν := by
    refine hg.mono' hwm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hnn : 0 ≤ weight H T s x := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hbd s hsa x).1
  have hexp : Integrable (fun x => Real.exp (H x + s * T x)) ν := hint
  have : NeZero ν := ⟨hν⟩
  have hprob : IsProbabilityMeasure (ν.tilted fun x => H x + s * T x) :=
    isProbabilityMeasure_tilted hexp
  intro G
  refine ⟨hint, hprob, ?_⟩

  have hm2 : Measurable (fun x => Real.exp (H x + s * T x) * T x ^ 2) := by
    fun_prop
  have hsq : Integrable (fun x => T x ^ 2) (ν.tilted fun x => H x + s * T x) := by
    refine (integrable_tilted_iff hexp (fun x => T x ^ 2)).2 ?_
    simp only [smul_eq_mul]
    refine hg.mono' hm2.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hnn : 0 ≤ Real.exp (H x + s * T x) * T x ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hEq : Real.exp (H x + s * T x) * T x ^ 2 = (T x) ^ 2 * weight H T s x := by
      unfold weight
      ring
    show ‖Real.exp (H x + s * T x) * T x ^ 2‖ ≤ g x
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hEq]
    exact (hbd s hsa x).2.2
  exact (memLp_two_iff_integrable_sq hT.aestronglyMeasurable).2 hsq

end Parisi.SingleTransfer.Proofs
