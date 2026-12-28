module
public import Parisi.AuxLevel.Statements.Regularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial MeasureTheory Filter Topology
open scoped ContDiff

private lemma hasDerivAt_alD_line {d : Dim} {L : Side} {f : Vec d L → ℝ}
    (hf : ContDiff ℝ ∞ f) (i j : Torus d L) (x : Vec d L) :
    HasDerivAt (fun t : ℝ => alD f i (x + t • Pi.single j 1)) (alDD f i j x) 0 := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
      ((fun t : ℝ => x + t • (Pi.single j 1 : Vec d L)) 0) := by
    simpa using (hf1.differentiable one_ne_zero x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single j 1 : Vec d L))
      (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Vec d L)).const_add x
  have hg := hd.comp_hasDerivAt (0 : ℝ) hline
  have hev := hg.clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single i 1 : Vec d L))
  simpa [alD, alDD] using hev

private lemma tendsto_slope_of_hasDerivAt {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivAt h h' 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[≠] 0)) :
    Tendsto (fun n => (s n)⁻¹ * (h (s n) - h 0)) atTop (𝓝 h') := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hh).comp hs
  simpa [Function.comp_def, smul_eq_mul, zero_add] using h1

private lemma measurable_of_slopes {α : Type*} [MeasurableSpace α] {F : ℕ → α → ℝ}
    {g : α → ℝ} (hF : ∀ n, Measurable (F n))
    (hlim : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (g a))) : Measurable g :=
  measurable_of_tendsto_metrizable' atTop hF (tendsto_pi_nhds.2 hlim)

private lemma measurable_pathAt_coord {d : Dim} {L : Side} (k : ℕ) (x : Torus d L) :
    Measurable (fun z : Inputs d L → ℝ => pathAt (pathPart z) k x) := by
  simp only [pathAt, pathPart]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte]
    exact measurable_pi_apply _
  · simp only [h, ↓reduceIte]
    exact measurable_const

private lemma measurable_pathAt_shift {d : Dim} {L : Side} (k : ℕ) (v : Vec d L) :
    Measurable (fun z : Inputs d L → ℝ => pathAt (pathPart z) k + v) :=
  Measurable.of_eval fun x => (measurable_pathAt_coord k x).add_const (v x)

public theorem ALHessMeas : Parisi.ALHessMeasStatement := by
  unfold Parisi.ALHessMeasStatement
  intro p d L hp hm k hk i j
  unfold Parisi.Spatial.pathFacts at hp
  have hC : ∀ z : Inputs d L → ℝ, ContDiff ℝ ∞ (levelFun p z 1 k) :=
    fun z => (hp.2.1 k hk z).1
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    · exact Set.mem_compl_singleton_iff.2 (inv_ne_zero (by positivity))
  refine measurable_of_slopes (F := fun (n : ℕ) (z : Inputs d L → ℝ) =>
      (((n : ℝ) + 1)⁻¹)⁻¹ * (alD (levelFun p z 1 k) i
        (pathAt (pathPart z) k + ((n : ℝ) + 1)⁻¹ • Pi.single j 1) -
      alD (levelFun p z 1 k) i (pathAt (pathPart z) k + (0 : ℝ) • Pi.single j 1))) ?_ ?_
  · intro n
    have hA : ∀ t : ℝ, Measurable (fun z : Inputs d L → ℝ =>
        alD (levelFun p z 1 k) i (pathAt (pathPart z) k + t • Pi.single j 1)) := fun t =>
      (hm k hk i).comp (measurable_id.prodMk (measurable_pathAt_shift k (t • Pi.single j 1)))
    exact ((hA _).sub (hA _)).const_mul _
  · intro z
    exact tendsto_slope_of_hasDerivAt (hasDerivAt_alD_line (hC z) i j (pathAt (pathPart z) k)) hs

end Parisi.AuxLevel.Proofs
