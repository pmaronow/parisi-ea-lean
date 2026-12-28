module
public import Parisi.SingleTransfer.Statements.Interpolation
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set Filter Topology
open Parisi.ST.Ip

theorem stDiff_meas_weight {Ω : Type} [MeasurableSpace Ω] {H T : Ω → ℝ}
    (hH : Measurable H) (hT : Measurable T) (u : ℝ) :
    Measurable (fun x => weight H T u x) := by
  have h1 : Measurable fun x => H x + u * T x := hH.add (measurable_const.mul hT)
  exact h1.exp

theorem stDiff_hasDerivAt {Ω : Type} (H T F : Ω → ℝ) (x : Ω) (u : ℝ) :
    HasDerivAt (fun v => weight H T v x * F x) (weight H T u x * (F x * T x)) u := by
  have h := ((((hasDerivAt_id' (x := u)).mul_const (T x)).const_add (H x)).exp).mul_const (F x)
  unfold weight
  exact h.congr_deriv (by ring)

public theorem StIpDifferentiate : Parisi.StIpDifferentiateStatement := by
  unfold Parisi.StIpDifferentiateStatement
  intro Ω inst ν H T hexp hdom s hs F hF hFb
  unfold expEnds at hexp
  obtain ⟨-, hH, hT, -, -⟩ := hexp
  unfold dominated at hdom
  obtain ⟨g, hg, hb⟩ := hdom
  unfold bounded at hFb
  obtain ⟨C, hC⟩ := hFb
  unfold rawDeriv
  have hF_le : ∀ x, |F x| ≤ |C| := fun x => (hC x).trans (le_abs_self C)
  have hw_pos : ∀ u x, 0 < weight H T u x := fun u x => Real.exp_pos _
  have key1 : ∀ u, |u| ≤ 3/2 → ∀ x, ‖weight H T u x * F x‖ ≤ |C| * g x := by
    intro u hu x
    obtain ⟨h1, -, -⟩ := hb u hu x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos u x)]
    calc weight H T u x * |F x| ≤ weight H T u x * |C| :=
          mul_le_mul_of_nonneg_left (hF_le x) (hw_pos u x).le
      _ = |C| * weight H T u x := mul_comm _ _
      _ ≤ |C| * g x := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
  have key2 : ∀ u, |u| ≤ 3/2 → ∀ x, ‖weight H T u x * (F x * T x)‖ ≤ |C| * g x := by
    intro u hu x
    obtain ⟨-, h2, -⟩ := hb u hu x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hw_pos u x)]
    calc weight H T u x * (|F x| * |T x|) = |F x| * (|T x| * weight H T u x) := by ring
      _ ≤ |C| * (|T x| * weight H T u x) :=
          mul_le_mul_of_nonneg_right (hF_le x) (mul_nonneg (abs_nonneg _) (hw_pos u x).le)
      _ ≤ |C| * g x := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
  have hmF : ∀ u, Measurable (fun x => weight H T u x * F x) :=
    fun u => (stDiff_meas_weight hH hT u).mul hF
  have hmFT : ∀ u, Measurable (fun x => weight H T u x * (F x * T x)) :=
    fun u => (stDiff_meas_weight hH hT u).mul (hF.mul hT)
  have hbnd : Integrable (fun x => |C| * g x) ν := hg.const_mul |C|
  have hs3 : |s| ≤ 3/2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint1 : Integrable (fun x => weight H T s x * F x) ν :=
    hbnd.mono' (hmF s).aestronglyMeasurable (ae_of_all ν (fun x => key1 s hs3 x))
  have hint2 : Integrable (fun x => weight H T s x * (F x * T x)) ν :=
    hbnd.mono' (hmFT s).aestronglyMeasurable (ae_of_all ν (fun x => key2 s hs3 x))
  have hS : Set.Ioo (-(3/2) : ℝ) (3/2) ∈ 𝓝 s :=
    Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun u x => weight H T u x * F x)
    (F' := fun u x => weight H T u x * (F x * T x))
    (x₀ := s) (s := Set.Ioo (-(3/2) : ℝ) (3/2)) (bound := fun x => |C| * g x)
    hS (Filter.Eventually.of_forall fun u => (hmF u).aestronglyMeasurable) hint1
    (hmFT s).aestronglyMeasurable
    (ae_of_all ν fun x u hu => key2 u (abs_le.mpr ⟨hu.1.le, hu.2.le⟩) x)
    hbnd
    (ae_of_all ν fun x u _ => stDiff_hasDerivAt H T F x u)
  exact ⟨hint1, hint2, hmain.2⟩

end Parisi.SingleTransfer.Proofs
